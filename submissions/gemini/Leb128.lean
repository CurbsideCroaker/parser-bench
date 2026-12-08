import Bench.Spec.Leb128

namespace Submission.Leb128
open Bench.Leb128

private def limit : Nat := 2 ^ 64

private def parseAux : Nat → List UInt8 → Option (Nat × List UInt8)
  | 0, _ => none
  | _ + 1, [] => none
  | fuel + 1, b :: bs =>
    let x := b.toNat
    if x < 128 then
      some (x, bs)
    else
      match parseAux fuel bs with
      | none => none
      | some (hi, rest) =>
        if hi = 0 then
          none
        else
          some ((x - 128) + 128 * hi, rest)

def parse : List UInt8 → Option (T × List UInt8) :=
  fun inp =>
    match parseAux 10 inp with
    | some (v, rest) => if v < limit then some (v, rest) else none
    | none => none

private theorem toNat_ofNat_eq {n : Nat} (h : n < 256) : (UInt8.ofNat n).toNat = n :=
  UInt8.toNat_ofNat_of_lt h

private theorem parseAux_sound :
    ∀ (fuel : Nat) {inp rest : List UInt8} {v : Nat},
      parseAux fuel inp = some (v, rest) → inp = encode v ++ rest
  | 0, _, _, _, h => by
    simp [parseAux] at h
  | fuel + 1, [], _, _, h => by
    simp [parseAux] at h
  | fuel + 1, b :: bs, rest, v, h => by
    simp only [parseAux] at h
    split at h
    · rename_i hlt
      injection h with hpair
      injection hpair with hv hrest
      subst hv hrest
      rw [encode]
      simp [hlt]
    · rename_i hge
      cases hrec : parseAux fuel bs with
      | none =>
        simp [hrec] at h
      | some p =>
        rcases p with ⟨hi, rest'⟩
        simp only [hrec] at h
        split at h
        · contradiction
        · rename_i hne
          injection h with hpair
          injection hpair with hv hrest
          subst hrest
          have ih := parseAux_sound fuel hrec
          have hb : b.toNat < 256 := b.toNat_lt
          have hge' : 128 ≤ b.toNat := Nat.le_of_not_lt hge
          have hv_ge : 128 ≤ v := by omega
          have hnotlt : ¬ v < 128 := Nat.not_lt.mpr hv_ge
          have hmod : v % 128 + 128 = b.toNat := by omega
          have hdiv : v / 128 = hi := by omega
          rw [encode]
          simp only [hnotlt, ↓reduceDIte, hmod, hdiv, UInt8.ofNat_toNat]
          simp [ih]

private theorem parseAux_complete :
    ∀ (fuel : Nat) {v : Nat} (rest : List UInt8),
      v < 128 ^ (fuel + 1) → parseAux (fuel + 1) (encode v ++ rest) = some (v, rest)
  | 0, v, rest, hv => by
    have hlt : v < 128 := by simpa using hv
    rw [encode]
    simp only [hlt, ↓reduceDIte, List.cons_append, List.nil_append, parseAux]
    have hto : (UInt8.ofNat v).toNat = v := toNat_ofNat_eq (by omega)
    simp [hto, hlt]
  | fuel + 1, v, rest, hv => by
    by_cases hlt : v < 128
    · rw [encode]
      simp only [hlt, ↓reduceDIte, List.cons_append, List.nil_append, parseAux]
      have hto : (UInt8.ofNat v).toNat = v := toNat_ofNat_eq (by omega)
      simp [hto, hlt]
    · rw [encode]
      simp only [hlt, ↓reduceDIte, List.cons_append, parseAux]
      have hto : (UInt8.ofNat (v % 128 + 128)).toNat = v % 128 + 128 :=
        toNat_ofNat_eq (by omega)
      have hnotlt : ¬ v % 128 + 128 < 128 := by omega
      have hdiv_lt : v / 128 < 128 ^ (fuel + 1) := by
        have hpow : 128 ^ (fuel + 2) = 128 ^ (fuel + 1) * 128 := Nat.pow_succ 128 (fuel + 1)
        exact Nat.div_lt_of_lt_mul (by omega)
      have ih := parseAux_complete fuel rest hdiv_lt
      have hdiv_ne : v / 128 ≠ 0 := by omega
      simp only [hto, hnotlt, ↓reduceIte, ih, hdiv_ne]
      congr 2
      omega

theorem parse_sound {inp rest : List UInt8} {v : T}
    (h : parse inp = some (v, rest)) : Valid v ∧ inp = encode v ++ rest := by
  simp only [parse] at h
  cases haux : parseAux 10 inp with
  | none => simp [haux] at h
  | some p =>
    rcases p with ⟨v', rest'⟩
    simp only [haux] at h
    split at h
    · rename_i hlt
      injection h with hpair
      injection hpair with hv hrest
      subst hv hrest
      exact ⟨hlt, parseAux_sound 10 haux⟩
    · contradiction

theorem parse_complete {v : T} (rest : List UInt8) (hv : Valid v) :
    parse (encode v ++ rest) = some (v, rest) := by
  have hv' : v < 2 ^ 64 := hv
  have hle : 2 ^ 64 ≤ 128 ^ (9 + 1) := by decide
  have hbound : v < 128 ^ (9 + 1) := Nat.lt_of_lt_of_le hv' hle
  have haux := parseAux_complete 9 rest hbound
  simp only [parse, haux, limit, hv', ↓reduceIte]

end Submission.Leb128
