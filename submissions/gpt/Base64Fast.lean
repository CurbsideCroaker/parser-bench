import Bench.Spec.Base64Fast

namespace Submission.Base64Fast

open Bench.Base64Fast
open Bench.Base64Line (sym pad enc)

-- The sentinel 64 lies just outside the alphabet.
@[inline] private def digit (b : UInt8) : Nat :=
  let n := b.toNat
  if 65 ≤ n && n ≤ 90 then n - 65
  else if 97 ≤ n && n ≤ 122 then n - 71
  else if 48 ≤ n && n ≤ 57 then n + 4
  else if b = 43 then 62
  else if b = 47 then 63
  else 64

private theorem alphabet :
    ∀ k : Fin 64, digit (sym k.val) = k.val ∧ sym k.val ≠ pad ∧ sym k.val ≠ 10 := by
  decide

private theorem inverseAlphabet :
    ∀ b : UInt8, digit b < 64 → sym (digit b) = b := by
  decide

@[inline] private def first (p q : Nat) := UInt8.ofNat (p * 4 + q / 16)
@[inline] private def second (q r : Nat) := UInt8.ofNat (q % 16 * 16 + r / 4)
@[inline] private def third (r s : Nat) := UInt8.ofNat (r % 4 * 64 + s)

private inductive Block where
  | one (a : UInt8)
  | two (a b : UInt8)
  | three (a b c : UInt8)

private def Block.bytes : Block → List UInt8
  | .one a => [a]
  | .two a b => [a, b]
  | .three a b c => [a, b, c]

@[inline] private def quartet (x y z w : UInt8) : Option Block :=
  let p := digit x
  let q := digit y
  if p < 64 ∧ q < 64 then
    if z = pad then
      if w = pad ∧ q % 16 = 0 then some (.one (first p q)) else none
    else
      let r := digit z
      if r < 64 then
        if w = pad then
          if r % 4 = 0 then some (.two (first p q) (second q r)) else none
        else
          let s := digit w
          if s < 64 then some (.three (first p q) (second q r) (third r s)) else none
      else none
  else none

private theorem unpack (p q r s : Nat)
    (hp : p < 64) (hq : q < 64) (hr : r < 64) (hs : s < 64) :
    (first p q).toNat / 4 = p ∧
    (first p q).toNat % 4 * 16 + (second q r).toNat / 16 = q ∧
    (second q r).toNat % 16 * 4 + (third r s).toNat / 64 = r ∧
    (third r s).toNat % 64 = s := by
  simp only [first, second, third, UInt8.toNat_ofNat']
  omega

private theorem quartet_sound {x y z w : UInt8} {k : Block}
    (h : quartet x y z w = some k) : enc k.bytes = [x, y, z, w] := by
  unfold quartet at h
  dsimp only at h
  split at h <;> try contradiction
  rename_i hpq
  obtain ⟨hp, hq⟩ := hpq
  have hx := inverseAlphabet x hp
  have hy := inverseAlphabet y hq
  split at h
  · rename_i hz
    split at h <;> try contradiction
    rename_i hwq
    obtain ⟨hw, hq0⟩ := hwq
    cases h
    obtain ⟨h₁, h₂, _, _⟩ := unpack (digit x) (digit y) 0 0 hp hq (by decide) (by decide)
    simp [second, hq0] at h₂
    simp [Block.bytes, enc, h₁, h₂, hx, hy, hz, hw]
  · split at h <;> try contradiction
    rename_i hr
    have hz := inverseAlphabet z hr
    split at h
    · rename_i hw
      split at h <;> try contradiction
      rename_i hr0
      cases h
      obtain ⟨h₁, h₂, h₃, _⟩ := unpack (digit x) (digit y) (digit z) 0 hp hq hr (by decide)
      simp [third, hr0] at h₃
      simp [Block.bytes, enc, h₁, h₂, h₃, hx, hy, hz, hw]
    · split at h <;> try contradiction
      rename_i hs
      cases h
      obtain ⟨h₁, h₂, h₃, h₄⟩ := unpack (digit x) (digit y) (digit z) (digit w) hp hq hr hs
      simp [Block.bytes, enc, h₁, h₂, h₃, h₄, hx, hy, hz, inverseAlphabet w hs]

private theorem pack (a b c : UInt8) :
    first (a.toNat / 4) (a.toNat % 4 * 16 + b.toNat / 16) = a ∧
    second (a.toNat % 4 * 16 + b.toNat / 16) (b.toNat % 16 * 4 + c.toNat / 64) = b ∧
    third (b.toNat % 16 * 4 + c.toNat / 64) (c.toNat % 64) = c := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hc := c.toNat_lt
  simp only [← UInt8.toNat_inj, first, second, third, UInt8.toNat_ofNat']
  omega

private theorem quartet_one (a : UInt8) :
    quartet (sym (a.toNat / 4)) (sym (a.toNat % 4 * 16)) pad pad = some (.one a) := by
  have ha := a.toNat_lt
  have hp : a.toNat / 4 < 64 := by omega
  have hq : a.toNat % 4 * 16 < 64 := by omega
  have h := (pack a 0 0).1
  simpa [quartet, (alphabet ⟨_, hp⟩).1, (alphabet ⟨_, hq⟩).1, hp, hq] using h

private theorem quartet_two (a b : UInt8) :
    quartet (sym (a.toNat / 4)) (sym (a.toNat % 4 * 16 + b.toNat / 16))
      (sym (b.toNat % 16 * 4)) pad = some (.two a b) := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hp : a.toNat / 4 < 64 := by omega
  have hq : a.toNat % 4 * 16 + b.toNat / 16 < 64 := by omega
  have hr : b.toNat % 16 * 4 < 64 := by omega
  obtain ⟨h₁, h₂, _⟩ := pack a b 0
  simp at h₂
  simp [quartet, (alphabet ⟨_, hp⟩).1, (alphabet ⟨_, hq⟩).1, (alphabet ⟨_, hr⟩).1,
    (alphabet ⟨_, hr⟩).2.1, hp, hq, hr, h₁, h₂]

private theorem quartet_three (a b c : UInt8) :
    quartet (sym (a.toNat / 4)) (sym (a.toNat % 4 * 16 + b.toNat / 16))
      (sym (b.toNat % 16 * 4 + c.toNat / 64)) (sym (c.toNat % 64)) =
      some (.three a b c) := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hc := c.toNat_lt
  have hp : a.toNat / 4 < 64 := by omega
  have hq : a.toNat % 4 * 16 + b.toNat / 16 < 64 := by omega
  have hr : b.toNat % 16 * 4 + c.toNat / 64 < 64 := by omega
  have hs : c.toNat % 64 < 64 := by omega
  obtain ⟨h₁, h₂, h₃⟩ := pack a b c
  simp [quartet, (alphabet ⟨_, hp⟩).1, (alphabet ⟨_, hq⟩).1, (alphabet ⟨_, hr⟩).1,
    (alphabet ⟨_, hs⟩).1, (alphabet ⟨_, hr⟩).2.1, (alphabet ⟨_, hs⟩).2.1,
    hp, hq, hr, hs, h₁, h₂, h₃]

-- Bounds-checked reads use zero at EOF. Zero is neither a symbol nor a line feed.
@[inline] private def readByte (bs : ByteArray) (i : Nat) : UInt8 :=
  if h : i < bs.size then bs[i] else 0

private def loop (bs : ByteArray) : Nat → Nat → ByteArray → Option (T × Nat)
  | 0, _, _ => none
  | fuel + 1, i, acc =>
    let x := readByte bs i
    if x = 10 then some (acc, i + 1)
    else if i + 3 < bs.size then
      match quartet x (readByte bs (i + 1)) (readByte bs (i + 2)) (readByte bs (i + 3)) with
      | none => none
      | some (.one a) =>
        if readByte bs (i + 4) = 10 then some (acc.push a, i + 5) else none
      | some (.two a b) =>
        if readByte bs (i + 4) = 10 then some ((acc.push a).push b, i + 5) else none
      | some (.three a b c) => loop bs fuel (i + 4) (((acc.push a).push b).push c)
    else none

def parse (bs : ByteArray) : Option (T × Nat) :=
  loop bs (bs.size + 1) 0 ByteArray.empty

-- Bridge the specification's list view to array indexing and pushes.
private theorem listLoop (bs : ByteArray) (i : Nat) (r : List UInt8) :
    ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
  have sizeEq : bs.size = bs.data.size := by cases bs; rfl
  rw [ByteArray.toList.loop.eq_1]
  split
  · rename_i h
    rw [listLoop bs (i + 1) _, List.reverse_cons, List.append_assoc]
    rw [List.drop_eq_getElem_cons (l := bs.data.toList) (i := i) (by simpa only [Array.length_toList, ← sizeEq] using h)]
    cases bs with
    | mk ar => simp [ByteArray.get!, getElem!_pos ar i h]
  · rename_i h
    rw [List.drop_eq_nil_of_le (by simpa only [Array.length_toList, ← sizeEq] using Nat.le_of_not_lt h), List.append_nil]
termination_by bs.size - i

private theorem listView (bs : ByteArray) : bs.toList = bs.data.toList := by
  simpa [ByteArray.toList] using listLoop bs 0 []

private theorem listLength (bs : ByteArray) : bs.toList.length = bs.size := by
  simp only [listView, Array.length_toList]
  rfl

private theorem listPush (bs : ByteArray) (a : UInt8) :
    (bs.push a).toList = bs.toList ++ [a] := by
  cases bs
  simp [listView, ByteArray.push]

private theorem arrayEq {x y : ByteArray} (h : x.toList = y.toList) : x = y := by
  apply ByteArray.ext
  exact Array.toList_inj.mp (by simpa only [listView] using h)

private theorem peel (bs : ByteArray) (i : Nat) (h : i < bs.size) :
    bs.toList.drop i = readByte bs i :: bs.toList.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (l := bs.toList) (i := i) (by simpa [listLength] using h)]
  simp [readByte, h, listView]
  rfl

private theorem newline (bs : ByteArray) (i : Nat) (h : readByte bs i = 10) :
    bs.toList.drop i = 10 :: bs.toList.drop (i + 1) := by
  have hi : i < bs.size := by
    by_cases hi : i < bs.size
    · exact hi
    · simp [readByte, hi] at h
  rw [peel bs i hi, h]

private theorem fourBytes (bs : ByteArray) (i : Nat) (h : i + 3 < bs.size) :
    bs.toList.drop i =
      [readByte bs i, readByte bs (i + 1), readByte bs (i + 2), readByte bs (i + 3)] ++
      bs.toList.drop (i + 4) := by
  rw [peel bs i (by omega), peel bs (i + 1) (by omega), peel bs (i + 2) (by omega),
    peel bs (i + 3) h]
  rfl

-- The accumulator contains all previously decoded triples. A successful call
-- accounts for exactly the newly decoded suffix, through its terminating LF.
private theorem loop_sound (bs : ByteArray) (fuel i : Nat) (acc : ByteArray)
    {v : T} {n : Nat} (h : loop bs fuel i acc = some (v, n)) :
    ∃ xs, v.toList = acc.toList ++ xs ∧
      bs.toList.drop i = enc xs ++ 10 :: bs.toList.drop n := by
  induction fuel generalizing i acc with
  | zero => simp [loop] at h
  | succ fuel ih =>
    rw [loop] at h
    dsimp only at h
    split at h
    · rename_i hx
      cases h
      exact ⟨[], by simp, by simpa [enc] using newline bs i hx⟩
    · split at h <;> try contradiction
      rename_i hsize
      have hfour := fourBytes bs i hsize
      cases hk : quartet (readByte bs i) (readByte bs (i + 1))
          (readByte bs (i + 2)) (readByte bs (i + 3)) with
      | none => simp [hk] at h
      | some k =>
        rw [← quartet_sound hk] at hfour
        cases k with
        | one a =>
          simp only [hk] at h
          split at h <;> try contradiction
          rename_i hlf
          cases h
          exact ⟨[a], listPush acc a, by rw [hfour, newline bs (i + 4) hlf]; rfl⟩
        | two a b =>
          simp only [hk] at h
          split at h <;> try contradiction
          rename_i hlf
          cases h
          exact ⟨[a, b], by simp [listPush, List.append_assoc],
            by rw [hfour, newline bs (i + 4) hlf]; rfl⟩
        | three a b c =>
          simp only [hk] at h
          obtain ⟨xs, hout, hin⟩ := ih _ _ h
          refine ⟨a :: b :: c :: xs, by simpa [listPush, List.append_assoc] using hout, ?_⟩
          rw [hfour, hin]
          rfl

theorem parse_sound {bs : ByteArray} {v : T} {n : Nat}
    (h : parse bs = some (v, n)) : Valid v ∧ bs.toList = encode v ++ bs.toList.drop n := by
  obtain ⟨xs, hout, hin⟩ := loop_sound bs _ 0 ByteArray.empty h
  have hv : v.toList = xs := by simpa [listView] using hout
  exact ⟨True.intro, by simpa [encode, Bench.Base64Line.encode, hv, List.append_assoc] using hin⟩

private theorem readHead {bs : ByteArray} {i : Nat} {x : UInt8} {tail : List UInt8}
    (h : bs.toList.drop i = x :: tail) : readByte bs i = x := by
  have hl := congrArg List.length h
  simp only [List.length_drop, listLength, List.length_cons] at hl
  rw [peel bs i (by omega)] at h
  exact (List.cons.inj h).1

private theorem runQuartet {bs : ByteArray} {i : Nat} {x y z w : UInt8} {tail : List UInt8}
    {k : Block} (fuel : Nat) (acc : ByteArray) (hx : x ≠ 10)
    (h : bs.toList.drop i = x :: y :: z :: w :: tail) (hk : quartet x y z w = some k) :
    bs.toList.drop (i + 4) = tail ∧
    loop bs (fuel + 1) i acc = (match k with
      | .one a => if readByte bs (i + 4) = 10 then some (acc.push a, i + 5) else none
      | .two a b => if readByte bs (i + 4) = 10 then some ((acc.push a).push b, i + 5) else none
      | .three a b c => loop bs fuel (i + 4) (((acc.push a).push b).push c)) := by
  have hl := congrArg List.length h
  simp only [List.length_drop, listLength, List.length_cons] at hl
  have hsize : i + 3 < bs.size := by omega
  rw [fourBytes bs i hsize] at h
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
  obtain ⟨h₁, h₂, h₃, h₄, htail⟩ := h
  exact ⟨htail, by cases k <;> simp [loop, h₁, h₂, h₃, h₄, hx, hsize, hk]⟩

private theorem firstSymbol (a : UInt8) : sym (a.toNat / 4) ≠ 10 :=
  (alphabet ⟨_, by have := a.toNat_lt; omega⟩).2.2

private theorem loop_complete (bs : ByteArray) (v : T) (rest : List UInt8)
    (fuel i : Nat) (acc : ByteArray) (xs : List UInt8)
    (hin : bs.toList.drop i = enc xs ++ 10 :: rest)
    (hout : v.toList = acc.toList ++ xs) (hf : (enc xs).length < fuel) :
    loop bs fuel i acc = some (v, i + (enc xs).length + 1) := by
  induction fuel generalizing i acc xs with
  | zero => omega
  | succ fuel ih =>
    cases xs with
    | nil =>
      have hlf := readHead (by simpa [enc] using hin : bs.toList.drop i = 10 :: rest)
      have heq : v = acc := arrayEq (by simpa using hout)
      simp [loop, enc, hlf, heq]
    | cons a xs =>
      cases xs with
      | nil =>
        obtain ⟨htail, hloop⟩ := runQuartet fuel acc (firstSymbol a) hin (quartet_one a)
        have hlf := readHead htail
        have heq : v = acc.push a := arrayEq (by simpa only [listPush] using hout)
        simp [hloop, hlf, heq, enc, Nat.add_assoc]
      | cons b xs =>
        cases xs with
        | nil =>
          obtain ⟨htail, hloop⟩ := runQuartet fuel acc (firstSymbol a) hin (quartet_two a b)
          have hlf := readHead htail
          have heq : v = (acc.push a).push b := arrayEq (by simpa [listPush, List.append_assoc] using hout)
          simp [hloop, hlf, heq, enc, Nat.add_assoc]
        | cons c xs =>
          obtain ⟨htail, hloop⟩ := runQuartet fuel acc (firstSymbol a) hin (quartet_three a b c)
          have hnext : v.toList = (((acc.push a).push b).push c).toList ++ xs := by
            simpa [listPush, List.append_assoc] using hout
          simp [enc] at hf
          dsimp only at hloop
          rw [hloop]
          rw [ih (i + 4) _ xs htail hnext (by omega)]
          simp only [enc, List.length_cons, Option.some.injEq, Prod.mk.injEq, true_and]
          omega

theorem parse_complete {v : T} (bs : ByteArray) (rest : List UInt8) (hv : Valid v)
    (he : bs.toList = encode v ++ rest) : parse bs = some (v, (encode v).length) := by
  cases hv
  have hl := congrArg List.length he
  simp [encode, Bench.Base64Line.encode, listLength] at hl
  have hin : bs.toList.drop 0 = enc v.toList ++ 10 :: rest := by
    simpa [encode, Bench.Base64Line.encode, List.append_assoc] using he
  have hout : v.toList = ByteArray.empty.toList ++ v.toList := by simp [listView]
  simpa [parse, encode, Bench.Base64Line.encode] using
    loop_complete bs v rest (bs.size + 1) 0 ByteArray.empty v.toList hin hout (by omega)


end Submission.Base64Fast
