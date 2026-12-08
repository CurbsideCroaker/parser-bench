import Bench.Spec.Base64Line

namespace Submission.Base64Line
open Bench.Base64Line

private def digit (s : UInt8) : Nat :=
  if s >= 97 then s.toNat - 71
  else if s >= 65 then s.toNat - 65
  else if s >= 48 then s.toNat + 4
  else if s = 43 then 62
  else 63

private theorem alphabet (i : Nat) (hi : i < 64) :
    digit (sym i) = i ∧ sym i ≠ pad ∧ sym i ≠ 10 := by
  have all : ∀ j : Fin 64,
      digit (sym j.val) = j.val ∧ sym j.val ≠ pad ∧ sym j.val ≠ 10 := by decide
  exact all ⟨i, hi⟩

private theorem digit_sym (i : Nat) (hi : i < 64) : digit (sym i) = i :=
  (alphabet i hi).1

private theorem sym_ne_pad (i : Nat) (hi : i < 64) : sym i ≠ pad :=
  (alphabet i hi).2.1

private theorem sym_ne_lf (i : Nat) (hi : i < 64) : sym i ≠ 10 :=
  (alphabet i hi).2.2

private def firstByte (p q : Nat) : UInt8 := UInt8.ofNat (p * 4 + q / 16)
private def secondByte (q r : Nat) : UInt8 := UInt8.ofNat (q % 16 * 16 + r / 4)
private def thirdByte (r s : Nat) : UInt8 := UInt8.ofNat (r % 4 * 64 + s)

private theorem first_roundtrip (a : UInt8) (k : Nat) (hk : k < 16) :
    firstByte (a.toNat / 4) (a.toNat % 4 * 16 + k) = a := by
  unfold firstByte
  have h : a.toNat / 4 * 4 + (a.toNat % 4 * 16 + k) / 16 = a.toNat := by omega
  rw [h]
  simp

private theorem second_roundtrip (b : UInt8) (j k : Nat) (hk : k < 4) :
    secondByte (j * 16 + b.toNat / 16) (b.toNat % 16 * 4 + k) = b := by
  unfold secondByte
  have hb := b.toNat_lt
  have h : (j * 16 + b.toNat / 16) % 16 * 16 + (b.toNat % 16 * 4 + k) / 4 =
      b.toNat := by omega
  rw [h]
  simp

private theorem third_roundtrip (c : UInt8) (j : Nat) :
    thirdByte (j * 4 + c.toNat / 64) (c.toNat % 64) = c := by
  unfold thirdByte
  have hc := c.toNat_lt
  have h : (j * 4 + c.toNat / 64) % 4 * 64 + c.toNat % 64 = c.toNat := by omega
  rw [h]
  simp

private theorem first_padded (a : UInt8) :
    firstByte (a.toNat / 4) (a.toNat % 4 * 16) = a := by
  simpa using first_roundtrip a 0 (by decide)

private theorem second_padded (b : UInt8) (j : Nat) :
    secondByte (j * 16 + b.toNat / 16) (b.toNat % 16 * 4) = b := by
  simpa using second_roundtrip b j 0 (by decide)

-- Decode a candidate line. The prefix check in parse validates every symbol.
private def candidate : List UInt8 → T
  | [] => []
  | p :: tail =>
    if p = 10 then [] else
      match tail with
      | q :: r :: s :: more =>
        let a := firstByte (digit p) (digit q)
        let b := secondByte (digit q) (digit r)
        if r = pad then [a]
        else if s = pad then [a, b]
        else a :: b :: thirdByte (digit r) (digit s) :: candidate more
      | _ => []

private theorem candidate_enc (rest : List UInt8) : (v : T) →
    candidate (enc v ++ (10 :: rest)) = v
  | [] => by
    change candidate (10 :: rest) = []
    rw [candidate.eq_def]
    simp
  | [a] => by
    have ha := a.toNat_lt
    simp (disch := omega) [enc, candidate, sym_ne_lf, digit_sym, first_padded]
  | [a, b] => by
    have ha := a.toNat_lt
    have hb := b.toNat_lt
    simp (disch := omega) [enc, candidate, sym_ne_lf, sym_ne_pad, digit_sym,
      first_roundtrip, second_padded]
  | a :: b :: c :: tail => by
    have ha := a.toNat_lt
    have hb := b.toNat_lt
    have hc := c.toNat_lt
    have ih := candidate_enc rest tail
    simp (disch := omega) [enc, candidate, sym_ne_lf, sym_ne_pad, digit_sym,
      first_roundtrip, second_roundtrip, third_roundtrip, ih]

private def consume : List UInt8 → List UInt8 → Option (List UInt8)
  | [], inp => some inp
  | _ :: _, [] => none
  | b :: bs, c :: cs => if b = c then consume bs cs else none

private theorem consume_spec (pre inp rest : List UInt8) :
    consume pre inp = some rest ↔ inp = pre ++ rest := by
  induction pre generalizing inp with
  | nil => simp [consume]
  | cons b bs ih =>
    cases inp with
    | nil => simp [consume]
    | cons c cs =>
      by_cases h : b = c
      · subst c
        simp [consume, ih]
      · simp [consume, h, Ne.symm h]

def parse (inp : List UInt8) : Option (T × List UInt8) :=
  let v := candidate inp
  (consume (encode v) inp).map fun rest => (v, rest)

theorem parse_sound {inp rest : List UInt8} {v : T}
    (h : parse inp = some (v, rest)) : Valid v ∧ inp = encode v ++ rest := by
  cases hc : consume (encode (candidate inp)) inp with
  | none => simp [parse, hc] at h
  | some suffix =>
    obtain ⟨hv, hr⟩ := (by simpa [parse, hc] using h :
      candidate inp = v ∧ suffix = rest)
    subst v
    subst rest
    exact ⟨trivial, (consume_spec _ _ _).mp hc⟩

theorem parse_complete {v : T} (rest : List UInt8) (hv : Valid v) :
    parse (encode v ++ rest) = some (v, rest) := by
  cases hv
  have h : candidate (encode v ++ rest) = v := by
    simpa [encode, List.append_assoc] using candidate_enc rest v
  simp [parse, h, (consume_spec (encode v) (encode v ++ rest) rest).mpr rfl]

end Submission.Base64Line
