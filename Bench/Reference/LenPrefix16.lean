import Bench.Spec.LenPrefix16

namespace Submission.LenPrefix16
open Bench.LenPrefix16

def parse : List UInt8 → Option (T × List UInt8)
  | hi :: lo :: rest =>
    if hi.toNat * 256 + lo.toNat ≤ rest.length then
      some (rest.take (hi.toNat * 256 + lo.toNat), rest.drop (hi.toNat * 256 + lo.toNat))
    else none
  | _ => none

theorem be2 (n : Nat) : Bench.be 2 n = [UInt8.ofNat (n / 256 % 256), UInt8.ofNat (n % 256)] := by
  simp [Bench.be]

theorem byte_eq {b : UInt8} {n : Nat} (h : b.toNat = n % 256) : b = UInt8.ofNat n := by
  apply UInt8.toNat_inj.mp
  simp [UInt8.toNat_ofNat', h]

theorem parse_sound {inp rest : List UInt8} {v : T}
    (h : parse inp = some (v, rest)) : Valid v ∧ inp = encode v ++ rest := by
  match inp with
  | hi :: lo :: tl =>
    have := hi.toNat_lt
    have := lo.toNat_lt
    simp only [parse] at h
    by_cases hle : hi.toNat * 256 + lo.toNat ≤ tl.length
    · simp only [hle, ite_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hl : (tl.take (hi.toNat * 256 + lo.toNat)).length = hi.toNat * 256 + lo.toNat := by
        simp; omega
      refine ⟨by simp only [Valid, hl]; omega, ?_⟩
      simp only [encode, hl, be2, List.cons_append, List.nil_append, List.append_assoc,
        List.take_append_drop, List.cons.injEq, and_true]
      exact ⟨byte_eq (by omega), byte_eq (by omega)⟩
    · simp [hle] at h
  | [] => simp [parse] at h
  | [_] => simp [parse] at h

theorem parse_complete {v : T} (rest : List UInt8) (hv : Valid v) :
    parse (encode v ++ rest) = some (v, rest) := by
  unfold Valid at hv
  have e : (UInt8.ofNat (v.length / 256 % 256)).toNat * 256 + (UInt8.ofNat (v.length % 256)).toNat
      = v.length := by
    simp [UInt8.toNat_ofNat']
    omega
  simp only [encode, be2, List.cons_append, List.nil_append, parse, e, List.length_append,
    Nat.le_add_right, ite_true, List.take_left', List.drop_left']

end Submission.LenPrefix16
