import Bench.Spec.DerInteger

namespace Submission.DerInteger
open Bench.DerInteger

private def addByte : Option Int → UInt8 → Option Int
  | none, b =>
    let n : Int := b.toNat
    some (if n < 128 then n else n - 256)
  | some i, b => some (i * 256 + (b.toNat : Int))

private theorem lowByte (i : Int) :
    ((UInt8.ofNat (i % 256).toNat).toNat : Int) = i % 256 := by
  have h : (i % 256).toNat < 256 := by omega
  simp [Nat.mod_eq_of_lt h] <;> omega

private theorem decodeTwos (i : Int) :
    (twos i).foldl addByte none = some i := by
  rw [twos]
  split
  next h =>
    simp only [List.foldl_cons, List.foldl_nil, addByte, lowByte]
    split <;> congr 1 <;> omega
  next h =>
    rw [List.foldl_append, decodeTwos (i / 256)]
    simp only [List.foldl_cons, List.foldl_nil, addByte, lowByte]
    congr 1
    omega
termination_by i.natAbs
decreasing_by omega

private theorem lengthBound (n : Nat) (i : Int)
    (lo : -(128 * 256 ^ n) ≤ i) (hi : i < 128 * 256 ^ n) :
    (twos i).length ≤ n + 1 := by
  induction n generalizing i with
  | zero =>
    simp only [Int.pow_zero, Int.mul_one] at lo hi
    rw [twos, ite_eq_left ⟨lo, hi⟩]
    simp
  | succ n ih =>
    rw [twos]
    split
    · simp
    · rw [List.length_append]
      have he : (128 : Int) * 256 ^ (n+1) = (128 * 256 ^ n) * 256 := by
        rw [Int.pow_succ, Int.mul_assoc]
      rw [he] at lo hi
      have hb := ih (i / 256) (by omega) (by omega)
      simpa using Nat.succ_le_succ hb

private theorem validLength {i : Int} (hv : Valid i) : (twos i).length < 256 := by
  have he : (128 : Int) * 256 ^ 125 = 2 ^ 1007 := by
    change (2 : Int)^7 * ((2 : Int)^8)^125 = 2^1007
    rw [← Int.pow_mul, ← Int.pow_add]
  have hb := lengthBound 125 i (by rw [he]; exact hv.1) (by rw [he]; exact hv.2)
  omega

private instance (i : Int) : Decidable (Valid i) :=
  inferInstanceAs (Decidable (-(2 ^ 1007) ≤ i ∧ i < 2 ^ 1007))

def parse : List UInt8 → Option (T × List UInt8)
  | tag :: len :: tail => do
    let bytes := tail.take len.toNat
    let i ← bytes.foldl addByte none
    if tag = 2 ∧ Valid i ∧ len = UInt8.ofNat (twos i).length ∧ bytes = twos i then
      return (i, tail.drop len.toNat)
    else none
  | _ => none

theorem parse_sound {inp rest : List UInt8} {v : T}
    (h : parse inp = some (v, rest)) : Valid v ∧ inp = encode v ++ rest := by
  cases inp with
  | nil => contradiction
  | cons tag inp =>
    cases inp with
    | nil => contradiction
    | cons len tail =>
      simp only [parse] at h
      cases he : (tail.take len.toNat).foldl addByte none with
      | none => simp [he] at h
      | some i =>
        simp only [he, bind, Option.bind] at h
        split at h
        next g =>
          obtain ⟨rfl, hv, hl, hb⟩ := g
          cases h
          refine ⟨hv, ?_⟩
          simp only [encode, List.cons_append, List.cons.injEq, true_and]
          exact ⟨hl, by rw [← hb, List.take_append_drop]⟩
        next => contradiction

theorem parse_complete {v : T} (rest : List UInt8) (hv : Valid v) :
    parse (encode v ++ rest) = some (v, rest) := by
  have hl : (UInt8.ofNat (twos v).length).toNat = (twos v).length := by
    simp [Nat.mod_eq_of_lt (validLength hv)]
  simp [encode, parse, hl, decodeTwos, hv]

end Submission.DerInteger
