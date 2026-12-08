import Bench.Spec.LenPrefix16

namespace Submission.LenPrefix16
open Bench.LenPrefix16

private def takeExactAux : Nat → List UInt8 → List UInt8 → Option (List UInt8 × List UInt8)
  | 0, acc, xs => some (acc.reverse, xs)
  | n + 1, acc, x :: xs => takeExactAux n (x :: acc) xs
  | _ + 1, _, [] => none

def parse : List UInt8 → Option (T × List UInt8)
  | b0 :: b1 :: xs =>
    let len := b0.toNat * 256 + b1.toNat
    takeExactAux len [] xs
  | _ => none

private theorem takeExactAux_sound : ∀ (n : Nat) (acc inp v rest : List UInt8),
    takeExactAux n acc inp = some (v, rest) →
    v.length = acc.length + n ∧ acc.reverse ++ inp = v ++ rest
  | 0, acc, inp, v, rest, h => by
    simp only [takeExactAux, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp
  | n + 1, acc, [], v, rest, h => by
    simp [takeExactAux] at h
  | n + 1, acc, x :: xs, v, rest, h => by
    simp only [takeExactAux] at h
    have ⟨hlen, happ⟩ := takeExactAux_sound n (x :: acc) xs v rest h
    constructor
    · simp only [List.length_cons] at hlen
      omega
    · simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at happ
      exact happ

private theorem takeExactAux_complete : ∀ (v acc rest : List UInt8),
    takeExactAux v.length acc (v ++ rest) = some (acc.reverse ++ v, rest)
  | [], acc, rest => by
    simp [takeExactAux]
  | x :: xs, acc, rest => by
    simp only [List.length_cons, List.cons_append, takeExactAux]
    rw [takeExactAux_complete xs (x :: acc) rest]
    simp

private theorem be2_eq (n : Nat) :
    Bench.be 2 n = [UInt8.ofNat ((n / 256) % 256), UInt8.ofNat (n % 256)] := by
  simp [Bench.be]

private theorem uint8_ofNat_toNat_eq {b : UInt8} : UInt8.ofNat b.toNat = b := by
  exact UInt8.ofNat_toNat

private theorem uint8_toNat_ofNat_lt {n : Nat} (hn : n < 256) : (UInt8.ofNat n).toNat = n := by
  simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hn]

theorem parse_sound {inp rest : List UInt8} {v : T}
    (h : parse inp = some (v, rest)) : Valid v ∧ inp = encode v ++ rest := by
  match inp with
  | [] => simp [parse] at h
  | [_] => simp [parse] at h
  | b0 :: b1 :: xs =>
    simp only [parse] at h
    have ⟨hlen, happ⟩ := takeExactAux_sound (b0.toNat * 256 + b1.toNat) [] xs v rest h
    simp only [List.length_nil, Nat.zero_add, List.reverse_nil, List.nil_append] at hlen happ
    have hb0 : b0.toNat < 256 := b0.toNat_lt
    have hb1 : b1.toNat < 256 := b1.toNat_lt
    constructor
    · unfold Valid
      omega
    · unfold encode
      rw [be2_eq, hlen, List.append_assoc, ← happ]
      have h0 : (b0.toNat * 256 + b1.toNat) / 256 % 256 = b0.toNat := by omega
      have h1 : (b0.toNat * 256 + b1.toNat) % 256 = b1.toNat := by omega
      rw [h0, h1, uint8_ofNat_toNat_eq, uint8_ofNat_toNat_eq]
      rfl

theorem parse_complete {v : T} (rest : List UInt8) (hv : Valid v) :
    parse (encode v ++ rest) = some (v, rest) := by
  unfold Valid at hv
  unfold encode
  rw [be2_eq, List.append_assoc]
  simp only [List.cons_append, List.nil_append, parse]
  have h0 : (UInt8.ofNat ((v.length / 256) % 256)).toNat = v.length / 256 := by
    rw [uint8_toNat_ofNat_lt (by omega)]
    omega
  have h1 : (UInt8.ofNat (v.length % 256)).toNat = v.length % 256 := by
    rw [uint8_toNat_ofNat_lt (by omega)]
  have hlen : (UInt8.ofNat ((v.length / 256) % 256)).toNat * 256 +
      (UInt8.ofNat (v.length % 256)).toNat = v.length := by
    omega
  rw [hlen]
  have hc := takeExactAux_complete v [] rest
  simpa using hc

end Submission.LenPrefix16
