import Bench.Spec.Utf8

namespace Submission.Utf8
open Bench.Utf8

private def candidate : List UInt8 → Nat
  | [] => 0
  | a :: tail =>
    if a.toNat < 0x80 then a.toNat
    else if a.toNat < 0xE0 then
      match tail with
      | b :: _ => (a.toNat - 0xC0) * 64 + (b.toNat - 0x80)
      | _ => 0
    else if a.toNat < 0xF0 then
      match tail with
      | b :: c :: _ =>
        (a.toNat - 0xE0) * 4096 + (b.toNat - 0x80) * 64 + (c.toNat - 0x80)
      | _ => 0
    else
      match tail with
      | b :: c :: d :: _ =>
        (a.toNat - 0xF0) * 262144 + (b.toNat - 0x80) * 4096 +
          (c.toNat - 0x80) * 64 + (d.toNat - 0x80)
      | _ => 0

private instance (v : T) : Decidable (Valid v) := by
  unfold Valid
  infer_instance

def parse (inp : List UInt8) : Option (T × List UInt8) :=
  let v := candidate inp
  let bytes := encode v
  if Valid v ∧ inp.take bytes.length = bytes then
    some (v, inp.drop bytes.length)
  else none

theorem parse_sound {inp rest : List UInt8} {v : T}
    (h : parse inp = some (v, rest)) : Valid v ∧ inp = encode v ++ rest := by
  simp only [parse] at h
  split at h
  next ok =>
    cases h
    exact ⟨ok.1, (List.take_append_drop _ _).symm.trans (congrArg (· ++ _) ok.2)⟩
  next => contradiction

private theorem byte_value (n : Nat) : (UInt8.ofNat n).toNat = n % 256 := rfl

private theorem candidate_encode (v : T) (rest : List UInt8) (hv : Valid v) :
    candidate (encode v ++ rest) = v := by
  change Nat at v
  have bound := hv.1
  unfold encode
  repeat' split
  all_goals
    simp only [List.cons_append, List.nil_append, candidate, byte_value]
    simp only [T] at *
    repeat' first | omega | split
theorem parse_complete {v : T} (rest : List UInt8) (hv : Valid v) :
    parse (encode v ++ rest) = some (v, rest) := by
  simp [parse, candidate_encode v rest hv, hv]

end Submission.Utf8
