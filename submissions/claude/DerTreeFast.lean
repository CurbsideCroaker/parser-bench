import Bench.Spec.DerTreeFast

namespace Submission.DerTreeFast
open Bench.DerTreeFast

/-! ## Executable parser -/

/-- Read a DER length at position `i` (bytes before `stop`).
Returns the length and the position after it. -/
def readLen (bs : ByteArray) (i stop : Nat) : Option (Nat × Nat) :=
  if i < stop then
    let b := (bs.get! i).toNat
    if b < 128 then some (b, i + 1)
    else if b = 0x81 then
      if i + 1 < stop then
        let n := (bs.get! (i + 1)).toNat
        if 128 ≤ n then some (n, i + 2) else none
      else none
    else if b = 0x82 then
      if i + 2 < stop then
        let n := (bs.get! (i + 1)).toNat * 256 + (bs.get! (i + 2)).toNat
        if 256 ≤ n then some (n, i + 3) else none
      else none
    else if b = 0x83 then
      if i + 3 < stop then
        let n := ((bs.get! (i + 1)).toNat * 256 + (bs.get! (i + 2)).toNat) * 256
          + (bs.get! (i + 3)).toNat
        if 65536 ≤ n then some (n, i + 4) else none
      else none
    else if b = 0x84 then
      if i + 4 < stop then
        let n := (((bs.get! (i + 1)).toNat * 256 + (bs.get! (i + 2)).toNat) * 256
          + (bs.get! (i + 3)).toNat) * 256 + (bs.get! (i + 4)).toNat
        if 16777216 ≤ n then some (n, i + 5) else none
      else none
    else none
  else none

theorem toList_loop (bs : ByteArray) : ∀ k i r, bs.size - i = k →
    ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
  intro k
  induction k with
  | zero =>
    intro i r hk
    rw [ByteArray.toList.loop.eq_1]
    have : ¬ i < bs.size := by omega
    simp only [this, ite_false]
    rw [List.drop_eq_nil_of_le (by simp; omega)]; simp
  | succ k ih =>
    intro i r hk
    rw [ByteArray.toList.loop.eq_1]
    have hi : i < bs.size := by omega
    simp only [hi, ite_true]
    rw [ih (i+1) _ (by omega)]
    rw [List.drop_eq_getElem_cons (i := i) (l := bs.data.toList) (by simpa using hi)]
    simp [ByteArray.get!, getElem!_pos bs.data i hi]

theorem toList_eq (bs : ByteArray) : bs.toList = bs.data.toList := by
  show ByteArray.toList.loop bs 0 [] = _
  simpa using toList_loop bs _ 0 [] rfl

theorem length_toList (bs : ByteArray) : bs.toList.length = bs.size := by
  simp [toList_eq]

theorem drop_cons {bs : ByteArray} {i : Nat} (h : i < bs.size) :
    bs.toList.drop i = bs.get! i :: bs.toList.drop (i+1) := by
  rw [toList_eq, List.drop_eq_getElem_cons (by simpa using h)]
  simp [ByteArray.get!, getElem!_pos bs.data i h]

theorem of_drop {bs : ByteArray} {i : Nat} {b : UInt8} {r : List UInt8}
    (h : bs.toList.drop i = b :: r) : bs.get! i = b ∧ bs.toList.drop (i+1) = r := by
  have hi : i < bs.size := by
    have := congrArg List.length h
    simp [length_toList] at this; omega
  rw [drop_cons hi] at h
  simpa using h

theorem extract_toList {bs : ByteArray} {j n : Nat} :
    (bs.extract j (j + n)).toList = (bs.toList.drop j).take n := by
  rw [toList_eq, toList_eq, ByteArray.data_extract, Array.toList_extract]
  simp

theorem drop_add {l a b : List UInt8} {i : Nat} (h : l.drop i = a ++ b) :
    l.drop (i + a.length) = b := by
  rw [← List.drop_drop, h, List.drop_left]

theorem ofNat_eq_iff (b : UInt8) (m : Nat) : UInt8.ofNat m = b ↔ m % 256 = b.toNat := by
  rw [← UInt8.toNat_inj]; simp

theorem eq_ofNat_iff (b : UInt8) (m : Nat) : b = UInt8.ofNat m ↔ b.toNat = m % 256 := by
  rw [← UInt8.toNat_inj]; simp

theorem drop_cons' {bs : ByteArray} {i j : Nat} (h : i < bs.size) (hj : j = i + 1) :
    bs.toList.drop i = bs.get! i :: bs.toList.drop j := by
  subst hj; exact drop_cons h

theorem encodeLen_1 {n : Nat} (h : n < 128) : Bench.DerTree.encodeLen n = [UInt8.ofNat n] := by
  simp [Bench.DerTree.encodeLen, h]
theorem encodeLen_2 {n : Nat} (h : 128 ≤ n) (h' : n < 256) :
    Bench.DerTree.encodeLen n = [0x81, UInt8.ofNat (n % 256)] := by
  simp [Bench.DerTree.encodeLen, Bench.be, show ¬ n < 128 by omega, show n < 2 ^ 8 by omega]
theorem encodeLen_3 {n : Nat} (h : 256 ≤ n) (h' : n < 65536) :
    Bench.DerTree.encodeLen n = [0x82, UInt8.ofNat (n / 256 % 256), UInt8.ofNat (n % 256)] := by
  simp [Bench.DerTree.encodeLen, Bench.be, show ¬ n < 128 by omega, show ¬ n < 2 ^ 8 by omega,
    show n < 2 ^ 16 by omega]
theorem encodeLen_4 {n : Nat} (h : 65536 ≤ n) (h' : n < 16777216) :
    Bench.DerTree.encodeLen n = [0x83, UInt8.ofNat (n / 256 / 256 % 256),
      UInt8.ofNat (n / 256 % 256), UInt8.ofNat (n % 256)] := by
  simp [Bench.DerTree.encodeLen, Bench.be, show ¬ n < 128 by omega, show ¬ n < 2 ^ 8 by omega,
    show ¬ n < 2 ^ 16 by omega, show n < 2 ^ 24 by omega]
theorem encodeLen_5 {n : Nat} (h : 16777216 ≤ n) :
    Bench.DerTree.encodeLen n = [0x84, UInt8.ofNat (n / 256 / 256 / 256 % 256),
      UInt8.ofNat (n / 256 / 256 % 256), UInt8.ofNat (n / 256 % 256), UInt8.ofNat (n % 256)] := by
  simp [Bench.DerTree.encodeLen, Bench.be, show ¬ n < 128 by omega, show ¬ n < 2 ^ 8 by omega,
    show ¬ n < 2 ^ 16 by omega, show ¬ n < 2 ^ 24 by omega]

theorem readLen_sound {bs : ByteArray} {i stop n j : Nat} (hs : stop ≤ bs.size)
    (h : readLen bs i stop = some (n, j)) :
    bs.toList.drop i = Bench.DerTree.encodeLen n ++ bs.toList.drop j := by
  unfold readLen at h
  have h1 := UInt8.toNat_lt (bs.get! i)
  have h2 := UInt8.toNat_lt (bs.get! (i+1))
  have h3 := UInt8.toNat_lt (bs.get! (i+2))
  have h4 := UInt8.toNat_lt (bs.get! (i+3))
  have h5 := UInt8.toNat_lt (bs.get! (i+4))
  dsimp only at h
  repeat' split at h
  all_goals (simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h)
  all_goals obtain ⟨rfl, rfl⟩ := h
  · rw [drop_cons (by omega : i < bs.size), encodeLen_1 (by omega)]
    simp <;> omega
  · rw [drop_cons (by omega : i < bs.size), drop_cons' (by omega : i + 1 < bs.size) rfl,
      encodeLen_2 (by omega) (by omega)]
    simp [← UInt8.toNat_inj] <;> omega
  · rw [drop_cons (by omega : i < bs.size), drop_cons' (by omega : i + 1 < bs.size) rfl,
      drop_cons' (by omega : i + 2 < bs.size) rfl, encodeLen_3 (by omega) (by omega)]
    simp [← UInt8.toNat_inj] <;> omega
  · rw [drop_cons (by omega : i < bs.size), drop_cons' (by omega : i + 1 < bs.size) rfl,
      drop_cons' (by omega : i + 2 < bs.size) rfl, drop_cons' (by omega : i + 3 < bs.size) rfl,
      encodeLen_4 (by omega) (by omega)]
    simp [← UInt8.toNat_inj] <;> omega
  · rw [drop_cons (by omega : i < bs.size), drop_cons' (by omega : i + 1 < bs.size) rfl,
      drop_cons' (by omega : i + 2 < bs.size) rfl, drop_cons' (by omega : i + 3 < bs.size) rfl,
      drop_cons' (by omega : i + 4 < bs.size) rfl, encodeLen_5 (by omega)]
    simp [← UInt8.toNat_inj] <;> omega

theorem get_of_drop {bs : ByteArray} {i : Nat} {l : List UInt8} (h : bs.toList.drop i = l)
    (k : Nat) (hk : k < l.length) : bs.get! (i + k) = l[k] := by
  have hik : i + k < bs.size := by
    have := congrArg List.length h
    simp [length_toList] at this; omega
  have h1 := drop_cons hik
  have h2 : bs.toList.drop (i + k) = l[k] :: l.drop (k + 1) := by
    rw [← List.drop_drop, h]; exact List.drop_eq_getElem_cons hk
  rw [h2] at h1
  injection h1 with h1
  exact h1.symm

theorem readLen_complete {bs : ByteArray} {i stop n : Nat} {rest : List UInt8}
    (hn : n < 2 ^ 32)
    (h : bs.toList.drop i = Bench.DerTree.encodeLen n ++ rest)
    (hle : i + (Bench.DerTree.encodeLen n).length ≤ stop) :
    readLen bs i stop = some (n, i + (Bench.DerTree.encodeLen n).length) := by
  have g0 := get_of_drop h 0
  have g1 := get_of_drop h 1
  have g2 := get_of_drop h 2
  have g3 := get_of_drop h 3
  have g4 := get_of_drop h 4
  simp only [Nat.add_zero] at g0
  unfold readLen
  by_cases c1 : n < 128
  · rw [encodeLen_1 c1] at g0 hle ⊢
    simp at g0 hle ⊢
    simp [g0, show i < stop by omega, Nat.mod_eq_of_lt (show n < 256 by omega), c1]
  by_cases c2 : n < 256
  · rw [encodeLen_2 (by omega) c2] at g0 g1 hle ⊢
    simp at g0 g1 hle ⊢
    simp [g0, g1, show i < stop by omega, show i + 1 < stop by omega]
    omega
  by_cases c3 : n < 65536
  · rw [encodeLen_3 (by omega) c3] at g0 g1 g2 hle ⊢
    simp at g0 g1 g2 hle ⊢
    simp [g0, g1, g2, show i < stop by omega, show i + 2 < stop by omega]
    omega
  by_cases c4 : n < 16777216
  · rw [encodeLen_4 (by omega) c4] at g0 g1 g2 g3 hle ⊢
    simp at g0 g1 g2 g3 hle ⊢
    simp [g0, g1, g2, g3, show i < stop by omega, show i + 3 < stop by omega]
    omega
  · rw [encodeLen_5 (by omega)] at g0 g1 g2 g3 g4 hle ⊢
    simp at g0 g1 g2 g3 g4 hle ⊢
    simp [g0, g1, g2, g3, g4, show i < stop by omega, show i + 4 < stop by omega]
    omega

theorem readLen_lt {bs : ByteArray} {i stop n j : Nat} (h : readLen bs i stop = some (n, j)) :
    i < j ∧ j ≤ stop ∧ n < 2 ^ 32 := by
  unfold readLen at h
  have h1 := UInt8.toNat_lt (bs.get! i)
  have h2 := UInt8.toNat_lt (bs.get! (i+1))
  have h3 := UInt8.toNat_lt (bs.get! (i+2))
  have h4 := UInt8.toNat_lt (bs.get! (i+3))
  have h5 := UInt8.toNat_lt (bs.get! (i+4))
  generalize (bs.get! i).toNat = a at h h1
  generalize (bs.get! (i+1)).toNat = b at h h2
  generalize (bs.get! (i+2)).toNat = c at h h3
  generalize (bs.get! (i+3)).toNat = d at h h4
  generalize (bs.get! (i+4)).toNat = e at h h5
  dsimp only at h
  repeat' split at h
  all_goals (simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h)
  all_goals omega

mutual
def parseNode (bs : ByteArray) (i stop : Nat) : Option (Node × Nat) :=
  if i < stop then
    let t := bs.get! i
    if t.toNat % 32 = 31 then none
    else
      match hl : readLen bs (i + 1) stop with
      | none => none
      | some (n, j) =>
        if _hjn : j + n ≤ stop then
          if t.toNat / 32 % 2 = 0 then
            some (.prim t (bs.extract j (j + n)), j + n)
          else
            have := readLen_lt hl
            match parseList bs j (j + n) [] with
            | none => none
            | some cs => some (.cons t cs, j + n)
        else none
  else none
termination_by (stop - i, 0)
decreasing_by
  apply Prod.Lex.left; omega

def parseList (bs : ByteArray) (i stop : Nat) (acc : List Node) : Option (List Node) :=
  if _hi : i < stop then
    match parseNode bs i stop with
    | none => none
    | some (v, j) =>
      if _hj : i < j then parseList bs j stop (v :: acc) else none
  else some acc.reverse
termination_by (stop - i, 1)
decreasing_by
  · apply Prod.Lex.right; omega
  · apply Prod.Lex.left; omega
end

def parse (bs : ByteArray) : Option (T × Nat) := parseNode bs 0 bs.size

open Bench.DerTree in
theorem sound_aux (bs : ByteArray) (N : Nat) :
    (∀ i stop v j, stop - i ≤ N → stop ≤ bs.size → parseNode bs i stop = some (v, j) →
      ValidNode (toTree v) ∧ j ≤ stop ∧
        bs.toList.drop i = Bench.DerTree.encode (toTree v) ++ bs.toList.drop j) ∧
    (∀ i stop acc vs, stop - i ≤ N → i ≤ stop → stop ≤ bs.size → parseList bs i stop acc = some vs →
      ∃ cs, vs = acc.reverse ++ cs ∧ ValidList (toTreeList cs) ∧
        bs.toList.drop i = encodeList (toTreeList cs) ++ bs.toList.drop stop) := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
  have node : ∀ i stop v j, stop - i ≤ N → stop ≤ bs.size → parseNode bs i stop = some (v, j) →
      ValidNode (toTree v) ∧ j ≤ stop ∧
        bs.toList.drop i = Bench.DerTree.encode (toTree v) ++ bs.toList.drop j := by
    intro i stop v j hN hs h
    rw [parseNode] at h
    split at h
    · rename_i hi
      dsimp only at h
      split at h
      · simp at h
      · rename_i ht
        split at h
        · simp at h
        · rename_i n j' hl
          obtain ⟨hl1, hl2, hl3⟩ := readLen_lt hl
          have hls := readLen_sound hs hl
          have hd0 := drop_cons (show i < bs.size by omega)
          split at h
          · rename_i hjn
            split at h
            · rename_i hp
              simp at h; obtain ⟨rfl, rfl⟩ := h
              have hx := extract_toList (bs := bs) (j := j') (n := n)
              have hlen : (bs.extract j' (j' + n)).toList.length = n := by
                rw [hx]; simp [length_toList]; omega
              refine ⟨⟨ht, hp, by omega⟩, hjn, ?_⟩
              simp only [toTree, Bench.DerTree.encode, hlen]
              rw [hd0, hls, hx, ← List.drop_drop]
              simp only [List.cons_append, List.append_assoc, List.take_append_drop]
            · rename_i hp
              split at h
              · simp at h
              · rename_i cs hcs
                simp at h; obtain ⟨rfl, rfl⟩ := h
                obtain ⟨cs', hcs', hv, hd⟩ := (ih n (by omega)).2 j' (j' + n) [] cs (by omega)
                  (by omega) (by omega) hcs
                rw [List.reverse_nil, List.nil_append] at hcs'
                subst hcs'
                have hlen : (encodeList (toTreeList cs)).length = n := by
                  have := congrArg List.length hd
                  simp [length_toList] at this; omega
                refine ⟨⟨ht, by omega, by omega, hv⟩, hjn, ?_⟩
                simp only [toTree, Bench.DerTree.encode, hlen]
                rw [hd0, hls, hd]
                simp
          · simp at h
    · simp at h
  refine ⟨node, ?_⟩
  intro i stop acc vs hN hle hs h
  rw [parseList] at h
  split at h
  · rename_i hi
    split at h
    · simp at h
    · rename_i v j hv
      split at h
      · rename_i hj
        obtain ⟨hvalid, hjs, hd⟩ := node i stop v j hN hs hv
        obtain ⟨cs, rfl, hcs, hd'⟩ := (ih (stop - j) (by omega)).2 j stop (v :: acc) vs (Nat.le_refl _) hjs hs h
        refine ⟨v :: cs, by simp, ?_, ?_⟩
        · simp [toTreeList, ValidList, hvalid, hcs]
        · rw [hd, hd']; simp [toTreeList, encodeList]
      · simp at h
  · rename_i hi
    simp at h; subst h
    have : i = stop := by omega
    subst this
    exact ⟨[], by simp, by simp [toTreeList, ValidList], by simp [toTreeList, encodeList]⟩

theorem toList_inj {a b : ByteArray} (h : a.toList = b.toList) : a = b := by
  rw [toList_eq, toList_eq] at h
  exact ByteArray.ext (Array.toList_inj.mp h)

theorem encode_length_pos (v : Bench.DerTree.Node) : 0 < (Bench.DerTree.encode v).length := by
  cases v <;> simp [Bench.DerTree.encode]

open Bench.DerTree in
theorem complete_aux (bs : ByteArray) (N : Nat) :
    (∀ v i stop rest, (Bench.DerTree.encode (toTree v)).length ≤ N → stop ≤ bs.size →
      ValidNode (toTree v) → bs.toList.drop i = Bench.DerTree.encode (toTree v) ++ rest →
      i + (Bench.DerTree.encode (toTree v)).length ≤ stop →
      parseNode bs i stop = some (v, i + (Bench.DerTree.encode (toTree v)).length)) ∧
    (∀ cs i stop acc rest, (encodeList (toTreeList cs)).length ≤ N → stop ≤ bs.size →
      ValidList (toTreeList cs) → bs.toList.drop i = encodeList (toTreeList cs) ++ rest →
      i + (encodeList (toTreeList cs)).length = stop →
      parseList bs i stop acc = some (acc.reverse ++ cs)) := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
  have node : ∀ v i stop rest, (Bench.DerTree.encode (toTree v)).length ≤ N → stop ≤ bs.size →
      ValidNode (toTree v) → bs.toList.drop i = Bench.DerTree.encode (toTree v) ++ rest →
      i + (Bench.DerTree.encode (toTree v)).length ≤ stop →
      parseNode bs i stop = some (v, i + (Bench.DerTree.encode (toTree v)).length) := by
    intro v i stop rest hN hs hv h hle
    cases v with
    | prim t c =>
      simp only [toTree, Bench.DerTree.encode, ValidNode] at hv h hle hN ⊢
      obtain ⟨hv1, hv2, hv3⟩ := hv
      simp only [List.cons_append, List.append_assoc] at h
      obtain ⟨e0, h1⟩ := of_drop h
      simp only [List.length_cons, List.length_append] at hle hN ⊢
      have hl := readLen_complete (stop := stop) hv3 h1 (by omega)
      have hd := drop_add h1
      have hx : bs.extract (i + 1 + (encodeLen c.toList.length).length)
          (i + 1 + (encodeLen c.toList.length).length + c.toList.length) = c := by
        apply toList_inj
        rw [extract_toList, hd, List.take_left' rfl]
      rw [parseNode]
      simp only [show i < stop by omega, ↓reduceIte, e0, hv1, hv2]
      split
      · rename_i heq; rw [hl] at heq; simp at heq
      · rename_i n j heq
        rw [hl] at heq; simp only [Option.some.injEq, Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        split
        · rw [hx]
          simp only [Option.some.injEq, Prod.mk.injEq, true_and]
          omega
        · exfalso; omega
    | cons t cs =>
      simp only [toTree, Bench.DerTree.encode, ValidNode] at hv h hle hN ⊢
      obtain ⟨hv1, hv2, hv3, hv4⟩ := hv
      simp only [List.cons_append, List.append_assoc] at h
      obtain ⟨e0, h1⟩ := of_drop h
      simp only [List.length_cons, List.length_append] at hle hN ⊢
      have hl := readLen_complete (stop := stop) hv3 h1 (by omega)
      have hd := drop_add h1
      have hc := (ih _ (show (encodeList (toTreeList cs)).length < N by omega)).2 cs
        (i + 1 + (encodeLen (encodeList (toTreeList cs)).length).length)
        (i + 1 + (encodeLen (encodeList (toTreeList cs)).length).length +
          (encodeList (toTreeList cs)).length) [] rest (Nat.le_refl _) (by omega) hv4 hd rfl
      rw [parseNode]
      simp only [show i < stop by omega, ↓reduceIte, e0, hv1, show ¬ t.toNat / 32 % 2 = 0 by omega]
      split
      · rename_i heq; rw [hl] at heq; simp at heq
      · rename_i n j heq
        rw [hl] at heq; simp only [Option.some.injEq, Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        split
        · simp only [hc, List.reverse_nil, List.nil_append, Option.some.injEq, Prod.mk.injEq,
            true_and]
          omega
        · exfalso; omega
  refine ⟨node, ?_⟩
  intro cs i stop acc rest hN hs hv h hle
  cases cs with
  | nil =>
    simp only [toTreeList, encodeList, List.length_nil, Nat.add_zero] at hle
    subst hle
    rw [parseList]
    simp
  | cons c cs =>
    simp only [toTreeList, encodeList, ValidList, List.length_append, List.append_assoc] at hv h hle hN
    have hpos := encode_length_pos (toTree c)
    have hn := node c i stop _ (by omega) hs hv.1 h (by omega)
    have hd := drop_add h
    have hl := (ih _ (show (encodeList (toTreeList cs)).length < N by omega)).2 cs
      (i + (Bench.DerTree.encode (toTree c)).length) stop (c :: acc) rest (Nat.le_refl _) hs hv.2 hd
      (by omega)
    rw [parseList]
    simp only [show i < stop by omega, ↓reduceDIte, hn]
    split
    · simp [hl]
    · exfalso; omega

theorem parse_sound {bs : ByteArray} {v : T} {n : Nat}
    (h : parse bs = some (v, n)) : Valid v ∧ bs.toList = encode v ++ bs.toList.drop n := by
  obtain ⟨hv, _, hd⟩ := (sound_aux bs bs.size).1 0 bs.size v n (by omega) (Nat.le_refl _) h
  exact ⟨hv, by simpa [encode] using hd⟩

theorem parse_complete {v : T} (bs : ByteArray) (rest : List UInt8) (hv : Valid v)
    (he : bs.toList = encode v ++ rest) : parse bs = some (v, (encode v).length) := by
  have hlen := congrArg List.length he
  simp only [List.length_append, length_toList] at hlen
  have := (complete_aux bs bs.size).1 v 0 bs.size rest (by unfold encode at hlen; omega)
    (Nat.le_refl _) hv (by simpa [encode] using he) (by unfold encode at hlen; omega)
  simpa [parse, encode] using this

end Submission.DerTreeFast
