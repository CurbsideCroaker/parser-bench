import Bench.Spec.DerInteger

namespace Submission.DerInteger
open Bench.DerInteger

/-- Decode a little-endian (reversed) two's complement byte list. -/
def decR : List UInt8 → Int
  | [] => 0
  | [b] => if b.toNat < 128 then (b.toNat : Int) else (b.toNat : Int) - 256
  | b :: c :: rest => decR (c :: rest) * 256 + (b.toNat : Int)

/-- Decode a big-endian two's complement byte list. -/
def decode (l : List UInt8) : Int := decR l.reverse

def validB (i : Int) : Bool := decide (-(2 ^ 1007) ≤ i ∧ i < 2 ^ 1007)

def parse : List UInt8 → Option (T × List UInt8)
  | t :: len :: r =>
    if t = 0x02 then
      let n := len.toNat
      let bytes := r.take n
      if bytes.length = n then
        let v := decode bytes
        if validB v = true ∧ twos v = bytes then some (v, r.drop n) else none
      else none
    else none
  | _ => none

theorem twos_ne_nil (i : Int) : twos i ≠ [] := by
  rw [twos]; split <;> simp

theorem byte_toNat (i : Int) :
    ((UInt8.ofNat (i % 256).toNat).toNat : Int) = i % 256 := by
  have h1 : 0 ≤ i % 256 := Int.emod_nonneg _ (by decide)
  have h2 : i % 256 < 256 := Int.emod_lt_of_pos _ (by decide)
  simp only [UInt8.toNat_ofNat', Nat.reducePow]
  omega

theorem decR_twos (i : Int) : decR (twos i).reverse = i := by
  rw [twos]
  split
  · rename_i h
    simp only [List.reverse_singleton, decR]
    have := byte_toNat i
    split <;> omega
  · rename_i h
    have ih := decR_twos (i / 256)
    rw [List.reverse_append]
    simp only [List.reverse_singleton, List.singleton_append]
    have hne : (twos (i / 256)).reverse ≠ [] := by
      simpa using twos_ne_nil (i / 256)
    obtain ⟨c, rest, hc⟩ : ∃ c rest, (twos (i / 256)).reverse = c :: rest := by
      cases h' : (twos (i / 256)).reverse with
      | nil => exact absurd h' hne
      | cons c rest => exact ⟨c, rest, rfl⟩
    rw [hc, decR, ← hc, ih, byte_toNat]
    omega
termination_by i.natAbs
decreasing_by omega

theorem twos_length_le (k : Nat) (i : Int)
    (h1 : -((2 : Int) ^ (8 * k + 7)) ≤ i) (h2 : i < (2 : Int) ^ (8 * k + 7)) :
    (twos i).length ≤ k + 1 := by
  induction k generalizing i with
  | zero =>
    rw [twos]
    simp at h1 h2
    split
    · simp
    · omega
  | succ k ih =>
    rw [twos]
    split
    · simp
    · rename_i h
      have hp : (2 : Int) ^ (8 * (k + 1) + 7) = (2 : Int) ^ (8 * k + 7) * 256 := by
        rw [show 8 * (k + 1) + 7 = (8 * k + 7) + 8 by omega, Int.pow_add]
        rfl
      rw [hp] at h1 h2
      have := ih (i / 256) (by omega) (by omega)
      simp
      omega

theorem valid_length {v : T} (hv : Valid v) : (twos v).length ≤ 126 :=
  twos_length_le 125 v hv.1 hv.2

theorem parse_sound {inp rest : List UInt8} {v : T}
    (h : parse inp = some (v, rest)) : Valid v ∧ inp = encode v ++ rest := by
  match inp, h with
  | t :: len :: r, h =>
    simp only [parse] at h
    split at h
    · rename_i ht
      split at h
      · rename_i hl
        split at h
        · rename_i hc
          obtain ⟨hvb, htw⟩ := hc
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨by simpa [validB, Valid] using hvb, ?_⟩
          simp only [encode, htw, hl, ht, List.cons_append, List.take_append_drop]
          simp
        · exact absurd h (by simp)
      · exact absurd h (by simp)
    · exact absurd h (by simp)

theorem parse_complete {v : T} (rest : List UInt8) (hv : Valid v) :
    parse (encode v ++ rest) = some (v, rest) := by
  have hlen := valid_length hv
  have hn : (UInt8.ofNat (twos v).length).toNat = (twos v).length := by
    simp only [UInt8.toNat_ofNat', Nat.reducePow]; omega
  have hdec : decode (twos v) = v := by
    simp [decode, decR_twos]
  simp only [encode, List.cons_append, parse, hn, List.take_left', List.drop_left', hdec]
  simp [validB, hv.1, hv.2]

end Submission.DerInteger
