import Bench.Spec.Utf8

namespace Submission.Utf8
open Bench.Utf8

/-- Candidate decoding: reads the lead byte, takes the indicated number of
following bytes and combines their payload bits. The result is then checked
against `encode` in `parse`. -/
def cand : List UInt8 → Option (Nat × List UInt8)
  | [] => none
  | b0 :: r =>
    let n0 := b0.toNat
    if n0 < 0x80 then some (n0, r)
    else if n0 < 0xE0 then
      match r with
      | b1 :: r' => some ((n0 - 0xC0) * 64 + (b1.toNat - 0x80), r')
      | _ => none
    else if n0 < 0xF0 then
      match r with
      | b1 :: b2 :: r' =>
        some ((n0 - 0xE0) * 4096 + (b1.toNat - 0x80) * 64 + (b2.toNat - 0x80), r')
      | _ => none
    else
      match r with
      | b1 :: b2 :: b3 :: r' =>
        some ((n0 - 0xF0) * 262144 + (b1.toNat - 0x80) * 4096
          + (b2.toNat - 0x80) * 64 + (b3.toNat - 0x80), r')
      | _ => none

def validB (c : T) : Bool :=
  decide (c < 0x110000 ∧ (c < 0xD800 ∨ 0xDFFF < c))

def parse (inp : List UInt8) : Option (T × List UInt8) :=
  match cand inp with
  | some (c, r) => if validB c && inp == encode c ++ r then some (c, r) else none
  | none => none

theorem parse_sound {inp rest : List UInt8} {v : T}
    (h : parse inp = some (v, rest)) : Valid v ∧ inp = encode v ++ rest := by
  unfold parse at h
  split at h
  · rename_i c r _
    split at h
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, beq_iff_eq, validB, decide_eq_true_eq] at hc
      exact ⟨hc.1, hc.2⟩
    · exact absurd h (by simp)
  · exact absurd h (by simp)

/-- `encode` restated over `Nat` so that `omega` recognises the arithmetic. -/
theorem encode_eq (c : Nat) : encode c =
    if c < 0x80 then [UInt8.ofNat c]
    else if c < 0x800 then
      [UInt8.ofNat (0xC0 + c / 64), UInt8.ofNat (0x80 + c % 64)]
    else if c < 0x10000 then
      [UInt8.ofNat (0xE0 + c / 4096), UInt8.ofNat (0x80 + c / 64 % 64),
        UInt8.ofNat (0x80 + c % 64)]
    else
      [UInt8.ofNat (0xF0 + c / 262144), UInt8.ofNat (0x80 + c / 4096 % 64),
        UInt8.ofNat (0x80 + c / 64 % 64), UInt8.ofNat (0x80 + c % 64)] := rfl

theorem cand_encode {v : Nat} (rest : List UInt8) (h1 : v < 0x110000) :
    cand (encode v ++ rest) = some (v, rest) := by
  rw [encode_eq]
  by_cases a : v < 0x80
  · simp only [a, ite_true, List.singleton_append, cand, UInt8.toNat_ofNat', Nat.reducePow]
    rw [ite_eq_left, Option.some.injEq, Prod.mk.injEq]
    · exact ⟨by omega, rfl⟩
    all_goals omega
  · by_cases b : v < 0x800
    · simp only [a, b, ite_true, ite_false, List.cons_append, List.nil_append, cand,
        UInt8.toNat_ofNat', Nat.reducePow]
      rw [ite_eq_right, ite_eq_left, Option.some.injEq, Prod.mk.injEq]
      · exact ⟨by omega, rfl⟩
      all_goals omega
    · by_cases c : v < 0x10000
      · simp only [a, b, c, ite_true, ite_false, List.cons_append, List.nil_append, cand,
          UInt8.toNat_ofNat', Nat.reducePow]
        rw [ite_eq_right, ite_eq_right, ite_eq_left, Option.some.injEq,
          Prod.mk.injEq]
        · exact ⟨by omega, rfl⟩
        all_goals omega
      · simp only [a, b, c, ite_false, List.cons_append, List.nil_append, cand,
          UInt8.toNat_ofNat', Nat.reducePow]
        rw [ite_eq_right, ite_eq_right, ite_eq_right, Option.some.injEq,
          Prod.mk.injEq]
        · exact ⟨by omega, rfl⟩
        all_goals omega

theorem parse_complete {v : T} (rest : List UInt8) (hv : Valid v) :
    parse (encode v ++ rest) = some (v, rest) := by
  unfold parse
  rw [cand_encode rest hv.1]
  have : validB v = true := by
    simp only [validB, decide_eq_true_eq]; exact hv
  simp [this]

end Submission.Utf8
