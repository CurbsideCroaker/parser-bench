import Bench.Spec.Leb128

namespace Submission.Leb128
open Bench.Leb128

private def readGroups : Nat → List UInt8 → Option (Nat × List UInt8)
  | 0, _ => none
  | _ + 1, [] => none
  | k + 1, b :: bs =>
    if b.toNat < 128 then some (b.toNat, bs)
    else
      match readGroups k bs with
      | none => none
      | some (high, rest) =>
        -- A continuation with zero upper groups would be non-minimal.
        if high = 0 then none
        else some (b.toNat - 128 + high * 128, rest)

def parse (inp : List UInt8) : Option (T × List UInt8) :=
  match readGroups 10 inp with
  | none => none
  | some (v, rest) => if v < 2 ^ 64 then some (v, rest) else none

private theorem readGroups_sound {k : Nat} {inp rest : List UInt8} {v : Nat}
    (h : readGroups k inp = some (v, rest)) : inp = encode v ++ rest := by
  induction k generalizing inp v rest with
  | zero => simp [readGroups] at h
  | succ k ih =>
    cases inp with
    | nil => simp [readGroups] at h
    | cons b bs =>
      by_cases hb : b.toNat < 128
      · simp [readGroups, hb] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [encode]
        simp [hb]
      · cases hr : readGroups k bs with
        | none => simp [readGroups, hb, hr] at h
        | some p =>
          obtain ⟨high, tail⟩ := p
          by_cases hz : high = 0
          · simp [readGroups, hb, hr, hz] at h
          · simp [readGroups, hb, hr, hz] at h
            obtain ⟨rfl, rfl⟩ := h
            have hbyte : b.toNat < 256 := b.toFin.isLt
            have hlarge : ¬ b.toNat - 128 + high * 128 < 128 := by omega
            have hd : (b.toNat - 128 + high * 128) / 128 = high := by omega
            have hm : (b.toNat - 128 + high * 128) % 128 + 128 = b.toNat := by omega
            rw [encode]
            rw [dite_eq_right hlarge, hd, hm, List.cons_append, ← ih hr]
            simp

private theorem readGroups_complete (k n : Nat) (rest : List UInt8)
    (hk : 0 < k) (bound : n < 128 ^ k) :
    readGroups k (encode n ++ rest) = some (n, rest) := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    rw [encode]
    by_cases hn : n < 128
    · have hbyte : (UInt8.ofNat n).toNat = n := by
        simp [Nat.mod_eq_of_lt (show n < 256 by omega)]
      simp [hn, readGroups, hbyte]
    · have hsmall : n % 128 + 128 < 256 := by omega
      have hbyte : (UInt8.ofNat (n % 128 + 128)).toNat = n % 128 + 128 := by
        simp [UInt8.toNat_ofNat, Nat.mod_eq_of_lt hsmall]
      have hcont : ¬ n % 128 + 128 < 128 := by omega
      have hquot : n / 128 < 128 ^ k := by
        rw [Nat.pow_succ] at bound
        omega
      have hpos : n / 128 ≠ 0 := by omega
      have hk' : 0 < k := by
        cases k with
        | zero => simp at hquot; omega
        | succ k => omega
      have value : n % 128 + 128 - 128 + n / 128 * 128 = n := by omega
      simp only [dite_eq_right hn, List.cons_append, readGroups, hbyte, ite_eq_right hcont,
        ih _ hk' hquot, ite_eq_right hpos, value]

theorem parse_sound {inp rest : List UInt8} {v : T}
    (h : parse inp = some (v, rest)) : Valid v ∧ inp = encode v ++ rest := by
  cases hr : readGroups 10 inp with
  | none => simp [parse, hr] at h
  | some p =>
    obtain ⟨n, tail⟩ := p
    by_cases hn : n < 2 ^ 64
    · simp [parse, hr, hn] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hn, readGroups_sound hr⟩
    · simp [parse, hr, hn] at h

theorem parse_complete {v : T} (rest : List UInt8) (hv : Valid v) :
    parse (encode v ++ rest) = some (v, rest) := by
  have hn : v < 2 ^ 64 := hv
  have bound : v < 128 ^ 10 := Nat.lt_of_lt_of_le hn (by decide)
  simp [parse, readGroups_complete 10 v rest (by decide) bound, hn]

end Submission.Leb128
