import Bench.Spec.DerTree

namespace Submission.DerTree
open Bench.DerTree

private def readBE (bytes : List UInt8) : Nat :=
  bytes.foldl (fun acc b => acc * 256 + b.toNat) 0

private theorem be_length (k n : Nat) : (Bench.be k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [Bench.be, ih]

private theorem readBE_be (k n : Nat) (hn : n < 256 ^ k) :
    readBE (Bench.be k n) = n := by
  induction k generalizing n with
  | zero =>
    simp at hn
    simp [Bench.be, readBE, show n = 0 by omega]
  | succ k ih =>
    have hd : n / 256 < 256 ^ k := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      simpa [Nat.pow_succ] using hn
    change readBE (Bench.be k (n / 256) ++ [UInt8.ofNat (n % 256)]) = n
    simp only [readBE, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change readBE (Bench.be k (n / 256)) * 256 + (UInt8.ofNat (n % 256)).toNat = n
    rw [ih _ hd]
    simp [UInt8.toNat_ofNat']
    omega

private def finishFrame (header : List UInt8) (n : Nat) (xs : List UInt8) :
    Option (List UInt8 × List UInt8) :=
  let body := xs.take n
  if n < 2 ^ 32 ∧ body.length = n ∧ header = encodeLen n then
    some (body, xs.drop n)
  else none

private def frame : List UInt8 → Option (List UInt8 × List UInt8)
  | [] => none
  | b :: xs =>
    if b.toNat < 128 then finishFrame [b] b.toNat xs
    else if b.toNat ≤ 132 then
      let k := b.toNat - 128
      let digits := xs.take k
      finishFrame (b :: digits) (readBE digits) (xs.drop k)
    else none

private theorem finish_sound {header xs body rest : List UInt8} {n : Nat}
    (h : finishFrame header n xs = some (body, rest)) :
    body.length < 2 ^ 32 ∧ header = encodeLen body.length ∧ xs = body ++ rest := by
  simp only [finishFrame] at h
  split at h
  next hc =>
    obtain ⟨hlt, heq, hh⟩ := hc
    cases h
    exact ⟨by rwa [heq], by rwa [heq], (List.take_append_drop ..).symm⟩
  next => contradiction

private theorem frame_sound {xs body rest : List UInt8}
    (h : frame xs = some (body, rest)) :
    body.length < 2 ^ 32 ∧ xs = encodeLen body.length ++ (body ++ rest) := by
  cases xs with
  | nil => contradiction
  | cons b xs =>
    simp only [frame] at h
    split at h
    · obtain ⟨hlt, hh, hx⟩ := finish_sound h
      exact ⟨hlt, by rw [← hh, hx]; rfl⟩
    · split at h
      · obtain ⟨hlt, hh, hx⟩ := finish_sound h
        refine ⟨hlt, ?_⟩
        rw [← hh, ← hx, List.cons_append, List.take_append_drop]
      · contradiction

private theorem finish_complete (c rest : List UInt8) (hc : c.length < 2 ^ 32) :
    finishFrame (encodeLen c.length) c.length (c ++ rest) = some (c, rest) := by
  simp [finishFrame, hc]

private theorem frame_long (b : UInt8) (k : Nat) (c rest : List UInt8)
    (hc : c.length < 2 ^ 32) (hb : ¬ b.toNat < 128) (hb' : b.toNat ≤ 132)
    (hk : b.toNat - 128 = k) (hn : c.length < 256 ^ k)
    (he : encodeLen c.length = b :: Bench.be k c.length) :
    frame (encodeLen c.length ++ (c ++ rest)) = some (c, rest) := by
  have hd := be_length k c.length
  generalize hds : Bench.be k c.length = ds at hd he
  rw [he, List.cons_append]
  simp only [frame, ite_eq_right hb, ite_eq_left hb', hk, ← hd, List.take_left, List.drop_left]
  rw [← he, ← hds, readBE_be _ _ hn]
  exact finish_complete _ _ hc

private theorem frame_complete (c rest : List UInt8) (hc : c.length < 2 ^ 32) :
    frame (encodeLen c.length ++ (c ++ rest)) = some (c, rest) := by
  by_cases h1 : c.length < 128
  · have he : encodeLen c.length = [UInt8.ofNat c.length] := by simp [encodeLen, h1]
    have hb : (UInt8.ofNat c.length).toNat = c.length := by
      simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (show c.length < 256 by omega)]
    rw [he]
    change frame (UInt8.ofNat c.length :: (c ++ rest)) = _
    simp only [frame, hb, ite_eq_left h1]
    rw [← he]
    exact finish_complete _ _ hc
  · by_cases h2 : c.length < 2 ^ 8
    · apply frame_long 0x81 1 _ _ hc (by decide) (by decide) (by decide) (by omega)
      simp [encodeLen, h1, h2]
    · by_cases h3 : c.length < 2 ^ 16
      · apply frame_long 0x82 2 _ _ hc (by decide) (by decide) (by decide) (by omega)
        simp [encodeLen, h1, h2, h3]
      · by_cases h4 : c.length < 2 ^ 24
        · apply frame_long 0x83 3 _ _ hc (by decide) (by decide) (by decide) (by omega)
          simp [encodeLen, h1, h2, h3, h4]
        · apply frame_long 0x84 4 _ _ hc (by decide) (by decide) (by decide) (by omega)
          simp [encodeLen, h1, h2, h3, h4]

-- The sibling loop accumulates children in reverse order. Both recursive
-- calls decrease the fuel, including on malformed input.
mutual
private def one : Nat → List UInt8 → Option (T × List UInt8)
  | 0, _ => none
  | _ + 1, [] => none
  | f + 1, t :: xs =>
    if t.toNat % 32 = 31 then none
    else
      match frame xs with
      | none => none
      | some (body, rest) =>
        if t.toNat / 32 % 2 = 0 then some (.prim t body, rest)
        else
          match many f body [] with
          | none => none
          | some cs => some (.cons t cs, rest)

private def many : Nat → List UInt8 → List Node → Option (List Node)
  | 0, _, _ => none
  | _ + 1, [], acc => some acc.reverse
  | f + 1, b :: xs, acc =>
    match one f (b :: xs) with
    | none => none
    | some (v, rest) => many f rest (v :: acc)
end

def parse (inp : List UInt8) : Option (T × List UInt8) :=
  one (2 * inp.length + 1) inp

private theorem sound_fuel (f : Nat) :
    (∀ inp v rest, one f inp = some (v, rest) →
      ValidNode v ∧ inp = encode v ++ rest) ∧
    (∀ inp acc cs, many f inp acc = some cs →
      ∃ vs, cs = acc.reverse ++ vs ∧ ValidList vs ∧ inp = encodeList vs) := by
  induction f with
  | zero =>
    constructor
    · intro inp v rest h
      simp [one] at h
    · intro inp acc cs h
      simp [many] at h
  | succ f ih =>
    obtain ⟨ihOne, ihMany⟩ := ih
    constructor
    · intro inp v rest h
      cases inp with
      | nil => simp [one] at h
      | cons t xs =>
        simp only [one] at h
        split at h
        · contradiction
        next ht =>
          cases hfr : frame xs with
          | none => simp [hfr] at h
          | some p =>
            obtain ⟨body, suffix⟩ := p
            obtain ⟨hlt, hx⟩ := frame_sound hfr
            simp only [hfr] at h
            split at h
            next hp =>
              cases h
              exact ⟨by simpa only [ValidNode] using And.intro ht (And.intro hp hlt),
                by simp [encode, hx, List.append_assoc]⟩
            next hp =>
              cases hm : many f body [] with
              | none => simp [hm] at h
              | some cs =>
                simp only [hm] at h
                cases h
                obtain ⟨vs, he, hv, hb⟩ := ihMany _ _ _ hm
                simp only [List.reverse_nil, List.nil_append] at he
                subst vs
                subst body
                refine ⟨?_, by simp [encode, hx, List.append_assoc]⟩
                exact ⟨ht, by omega, hlt, hv⟩
    · intro inp acc cs h
      cases inp with
      | nil =>
        simp only [many, Option.some.injEq] at h
        exact ⟨[], by simp [h], by simp [ValidList], by simp [encodeList]⟩
      | cons b xs =>
        simp only [many] at h
        cases ho : one f (b :: xs) with
        | none => simp [ho] at h
        | some p =>
          obtain ⟨v, rest⟩ := p
          simp only [ho] at h
          obtain ⟨hv, hx⟩ := ihOne _ _ _ ho
          obtain ⟨vs, he, hvs, hr⟩ := ihMany _ _ _ h
          exact ⟨v :: vs, by simpa [List.append_assoc] using he,
            ⟨hv, hvs⟩, by simpa only [encodeList, hr] using hx⟩

theorem parse_sound {inp rest : List UInt8} {v : T}
    (h : parse inp = some (v, rest)) : Valid v ∧ inp = encode v ++ rest :=
  (sound_fuel _).1 _ _ _ h

private theorem encode_pos (v : T) : 0 < (encode v).length := by
  cases v <;> simp [encode]

private theorem many_next (f : Nat) (inp : List UInt8) (acc : List Node) (h : inp ≠ []) :
    many (f + 1) inp acc =
      match one f inp with
      | none => none
      | some (v, rest) => many f rest (v :: acc) := by
  cases inp with
  | nil => contradiction
  | cons b xs => rw [many]

-- A node of encoded size n needs at most 2*n steps. The list loop
-- gets one extra step so it can recognize the end of an empty payload.
private theorem complete_fuel (f : Nat) :
    (∀ (v : T) rest, ValidNode v → 2 * (encode v).length ≤ f →
      one f (encode v ++ rest) = some (v, rest)) ∧
    (∀ vs acc, ValidList vs → 2 * (encodeList vs).length + 1 ≤ f →
      many f (encodeList vs) acc = some (acc.reverse ++ vs)) := by
  induction f with
  | zero =>
    constructor
    · intro v rest hv hf
      have := encode_pos v
      omega
    · intro vs acc hv hf
      omega
  | succ f ih =>
    obtain ⟨ihOne, ihMany⟩ := ih
    constructor
    · intro v rest hv hf
      cases v with
      | prim t c =>
        obtain ⟨ht, hp, hc⟩ := hv
        simp only [encode, List.cons_append, List.append_assoc, one,
          ite_eq_right ht, frame_complete c rest hc, ite_eq_left hp]
      | cons t cs =>
        obtain ⟨ht, hp, hc, hv⟩ := hv
        have hb : t.toNat / 32 % 2 ≠ 0 := by omega
        have hf' : 2 * (encodeList cs).length + 1 ≤ f := by
          simp only [encode, List.length_cons, List.length_append] at hf
          omega
        simp only [encode, List.cons_append, List.append_assoc, one,
          ite_eq_right ht, frame_complete _ rest hc, ite_eq_right hb,
          ihMany cs [] hv hf', List.reverse_nil, List.nil_append]
    · intro vs acc hv hf
      cases vs with
      | nil => simp [encodeList, many]
      | cons v vs =>
        obtain ⟨hv, hvs⟩ := hv
        simp only [encodeList, List.length_append] at hf
        have hn := encode_pos v
        have hne : encode v ++ encodeList vs ≠ [] := by
          intro he
          have := congrArg List.length he
          simp only [List.length_append, List.length_nil] at this
          omega
        rw [encodeList, many_next _ _ _ hne, ihOne v _ hv (by omega)]
        simpa [List.append_assoc] using ihMany vs (v :: acc) hvs (by omega)

theorem parse_complete {v : T} (rest : List UInt8) (hv : Valid v) :
    parse (encode v ++ rest) = some (v, rest) := by
  apply (complete_fuel _).1 v rest hv
  simp only [List.length_append]
  omega

end Submission.DerTree
