import Bench.Spec.DerTlv

namespace Submission.DerTlv
open Bench.DerTlv

/-- Big-endian value of a byte list. -/
def val (l : List UInt8) : Nat := l.foldl (fun a b => a * 256 + b.toNat) 0

/-- Read `k` bytes as a big-endian number. -/
def readBE (k : Nat) (l : List UInt8) : Option (Nat × List UInt8) :=
  if k ≤ l.length then some (val (l.take k), l.drop k) else none

/-- Read a length field (minimality is enforced later by re-encoding). -/
def readLen : List UInt8 → Option (Nat × List UInt8)
  | [] => none
  | b :: r => if b.toNat < 128 then some (b.toNat, r) else readBE (b.toNat - 128) r

instance decValid (v : T) : Decidable (Valid v) :=
  inferInstanceAs (Decidable (_ ∧ _))

def parse : List UInt8 → Option (T × List UInt8)
  | [] => none
  | t :: r1 =>
    match readLen r1 with
    | none => none
    | some (n, r2) =>
      if n ≤ r2.length then
        let v : T := ⟨t, r2.take n⟩
        if Valid v ∧ encode v ++ r2.drop n = t :: r1 then some (v, r2.drop n) else none
      else none

theorem val_snoc (xs : List UInt8) (b : UInt8) : val (xs ++ [b]) = val xs * 256 + b.toNat := by
  simp [val, List.foldl_append]

theorem be_length : ∀ k n, (Bench.be k n).length = k
  | 0, _ => rfl
  | k + 1, n => by simp [Bench.be, be_length k]

theorem val_be : ∀ k n, val (Bench.be k n) = n % 256 ^ k
  | 0, n => by simp [Bench.be, val, Nat.mod_one]
  | k + 1, n => by
    rw [Bench.be, val_snoc, val_be k]
    have h1 : (UInt8.ofNat (n % 256)).toNat = n % 256 := by
      simp
    rw [h1, Nat.pow_succ', Nat.mod_mul]
    omega

theorem readBE_be (k n : Nat) (rest : List UInt8) :
    readBE k (Bench.be k n ++ rest) = some (n % 256 ^ k, rest) := by
  have hl := be_length k n
  simp [readBE, hl, val_be, List.take_left', List.drop_left']

theorem readLen_encodeLen (n : Nat) (hn : n < 2 ^ 32) (rest : List UInt8) :
    readLen (encodeLen n ++ rest) = some (n, rest) := by
  unfold encodeLen
  by_cases h0 : n < 128
  · have hm : n % 256 = n := Nat.mod_eq_of_lt (by omega)
    simp [h0, readLen, hm]
  · by_cases h1 : n < 2 ^ 8
    · simp [h0, h1, readLen, readBE_be]
    · by_cases h2 : n < 2 ^ 16
      · simp [h0, h1, h2, readLen, readBE_be]
      · by_cases h3 : n < 2 ^ 24
        · simp [h0, h1, h2, h3, readLen, readBE_be]
        · simp [h0, h1, h2, h3, readLen, readBE_be]
          omega

theorem parse_sound {inp rest : List UInt8} {v : T}
    (h : parse inp = some (v, rest)) : Valid v ∧ inp = encode v ++ rest := by
  match inp, h with
  | t :: r1, h =>
    simp only [parse] at h
    split at h
    · cases h
    · rename_i n r2 _
      split at h
      · split at h
        · rename_i hc
          cases h
          exact ⟨hc.1, hc.2.symm⟩
        · cases h
      · cases h

theorem parse_complete {v : T} (rest : List UInt8) (hv : Valid v) :
    parse (encode v ++ rest) = some (v, rest) := by
  obtain ⟨t, c⟩ := v
  have hl : c.length < 2 ^ 32 := hv.2
  simp only [encode, List.cons_append, List.append_assoc, parse,
    readLen_encodeLen c.length hl]
  have h1 : c.length ≤ (c ++ rest).length := by simp
  have h2 : (c ++ rest).take c.length = c := List.take_left' rfl
  have h3 : (c ++ rest).drop c.length = rest := List.drop_left' rfl
  simp only [h1, h2, h3, ite_true]
  simp [hv]

end Submission.DerTlv
