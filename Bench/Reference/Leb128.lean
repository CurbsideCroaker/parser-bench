import Bench.Spec.Leb128

namespace Submission.Leb128
open Bench.Leb128

/-- Decode without the 2^64 bound. The tail value must be nonzero, which is
exactly the shortest-form condition. -/
def go : List UInt8 → Option (Nat × List UInt8)
  | b :: rest =>
    if b.toNat < 128 then some (b.toNat, rest)
    else
      match go rest with
      | some (m, r) => if m = 0 then none else some (b.toNat - 128 + 128 * m, r)
      | none => none
  | [] => none

def parse (inp : List UInt8) : Option (T × List UInt8) :=
  match go inp with
  | some (v, r) => if v < 18446744073709551616 then some (v, r) else none
  | none => none

theorem encode_small {n : Nat} (h : n < 128) : encode n = [UInt8.ofNat n] := by
  rw [encode]; simp [h]

theorem encode_big {n : Nat} (h : ¬ n < 128) :
    encode n = UInt8.ofNat (n % 128 + 128) :: encode (n / 128) := by
  rw [encode]; simp [h]

theorem byte_of_toNat {b : UInt8} {n : Nat} (h : b.toNat = n) (hn : n < 256) : b = UInt8.ofNat n := by
  apply UInt8.toNat_inj.mp
  simp [UInt8.toNat_ofNat', h]
  omega

theorem go_sound : ∀ {inp rest : List UInt8} {v : Nat},
    go inp = some (v, rest) → inp = encode v ++ rest
  | [], _, _, h => by simp [go] at h
  | b :: tl, rest, v, h => by
    have hb := b.toNat_lt
    simp only [go] at h
    by_cases h0 : b.toNat < 128
    · simp only [h0, ite_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [encode_small h0, ← byte_of_toNat rfl hb]
      rfl
    · simp only [h0, ite_false] at h
      split at h
      · rename_i m r hg
        by_cases hm : m = 0
        · simp [hm] at h
        · simp only [hm, ite_false, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          rw [go_sound hg, encode_big (n := b.toNat - 128 + 128 * m) (by omega),
            show (b.toNat - 128 + 128 * m) / 128 = m by omega,
            show (b.toNat - 128 + 128 * m) % 128 + 128 = b.toNat by omega,
            ← byte_of_toNat rfl hb]
          rfl
      · cases h

theorem go_encode (n : Nat) (rest : List UInt8) : go (encode n ++ rest) = some (n, rest) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases h : n < 128
    · rw [encode_small h]
      have e : (UInt8.ofNat n).toNat = n := by simp [UInt8.toNat_ofNat']; omega
      simp [go, e, h]
    · rw [encode_big h]
      have e : (UInt8.ofNat (n % 128 + 128)).toNat = n % 128 + 128 := by
        simp [UInt8.toNat_ofNat']; omega
      simp only [List.cons_append, go, e, show ¬ n % 128 + 128 < 128 by omega, ite_false,
        ih (n / 128) (by omega), show ¬ n / 128 = 0 by omega,
        show n % 128 + 128 - 128 + 128 * (n / 128) = n by omega]

theorem parse_sound {inp rest : List UInt8} {v : Nat}
    (h : parse inp = some (v, rest)) : Valid v ∧ inp = encode v ++ rest := by
  unfold parse at h
  split at h
  · rename_i w r hg
    by_cases hw : w < 18446744073709551616
    · simp only [hw, ite_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by simp only [Valid, Nat.reducePow]; exact hw, go_sound hg⟩
    · simp [hw] at h
  · cases h

theorem parse_complete {v : Nat} (rest : List UInt8) (hv : Valid v) :
    parse (encode v ++ rest) = some (v, rest) := by
  simp only [Valid, Nat.reducePow] at hv
  simp [parse, go_encode, hv]

end Submission.Leb128
