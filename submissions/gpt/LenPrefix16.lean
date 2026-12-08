import Bench.Spec.LenPrefix16

namespace Submission.LenPrefix16
open Bench.LenPrefix16

private def bodyLength (hi lo : UInt8) : Nat :=
  hi.toNat * 256 + lo.toNat

def parse : List UInt8 → Option (T × List UInt8)
  | hi :: lo :: input =>
    let n := bodyLength hi lo
    let body := input.take n
    if body.length = n then some (body, input.drop n) else none
  | _ => none

private theorem byteBound (b : UInt8) : b.toNat < 256 :=
  b.toBitVec.isLt

private theorem header_roundtrip (hi lo : UInt8) :
    Bench.be 2 (bodyLength hi lo) = [hi, lo] := by
  have hh := byteBound hi
  have hl := byteBound lo
  have hdiv : bodyLength hi lo / 256 = hi.toNat := by unfold bodyLength; omega
  have hmod : bodyLength hi lo % 256 = lo.toNat := by unfold bodyLength; omega
  simp [Bench.be, hdiv, hmod, Nat.mod_eq_of_lt hh]

theorem parse_sound {inp rest : List UInt8} {v : T}
    (h : parse inp = some (v, rest)) : Valid v ∧ inp = encode v ++ rest := by
  cases inp with
  | nil => simp [parse] at h
  | cons hi tail =>
    cases tail with
    | nil => simp [parse] at h
    | cons lo input =>
      simp only [parse] at h
      split at h
      · rename_i hlen
        cases h
        constructor
        · unfold Valid
          rw [hlen]
          have hh := byteBound hi
          have hl := byteBound lo
          unfold bodyLength
          omega
        · simp [encode, hlen, header_roundtrip]
      · contradiction

theorem parse_complete {v : T} (rest : List UInt8) (hv : Valid v) :
    parse (encode v ++ rest) = some (v, rest) := by
  have hn : v.length < 65536 := hv
  have hread : bodyLength (UInt8.ofNat (v.length / 256 % 256))
      (UInt8.ofNat (v.length % 256)) = v.length := by
    simp [bodyLength]
    omega
  simp [encode, Bench.be, parse, hread]

end Submission.LenPrefix16
