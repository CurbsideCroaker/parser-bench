import Bench.Spec.DerTlv

namespace Submission.DerTlv
open Bench.DerTlv

private def readLen : List UInt8 → Nat
  | [] => 0
  | b :: bs =>
    if b.toNat < 128 then b.toNat
    else (bs.take (b.toNat - 128)).foldl (fun a d => a * 256 + d.toNat) 0

private theorem readLen_encode (n : Nat) (tail : List UInt8) (hn : n < 2 ^ 32) :
    readLen (encodeLen n ++ tail) = n := by
  unfold encodeLen
  split <;> rename_i h
  · have hn' : n % 256 = n := Nat.mod_eq_of_lt (by omega)
    simp [readLen, UInt8.toNat_ofNat', hn', h]
  · repeat' first | split
    all_goals
      simp [Bench.be, readLen, UInt8.toNat_ofNat']
      omega

def parse : List UInt8 → Option (T × List UInt8)
  | [] => none
  | tag :: body =>
    let n := readLen body
    let header := encodeLen n
    let bytes := body.drop header.length
    let payload := bytes.take n
    if tag.toNat % 32 ≠ 31 ∧ n < 2 ^ 32 ∧
        body.take header.length = header ∧ payload.length = n then
      some (⟨tag, payload⟩, bytes.drop n)
    else none

theorem parse_sound {inp rest : List UInt8} {v : T}
    (h : parse inp = some (v, rest)) : Valid v ∧ inp = encode v ++ rest := by
  cases inp with
  | nil => simp [parse] at h
  | cons tag body =>
    simp only [parse] at h
    split at h
    · rename_i ok
      obtain ⟨htag, hn, hheader, hlen⟩ := ok
      cases h
      constructor
      · exact ⟨htag, Nat.lt_of_le_of_lt (Nat.le_of_eq hlen) hn⟩
      · simp only [encode, List.cons_append, List.cons.injEq, true_and,
          List.append_assoc]
        rw [hlen, List.take_append_drop]
        simpa only [hheader] using
          (List.take_append_drop (encodeLen (readLen body)).length body).symm
    · contradiction

theorem parse_complete {v : T} (rest : List UInt8) (hv : Valid v) :
    parse (encode v ++ rest) = some (v, rest) := by
  rcases v with ⟨tag, contents⟩
  obtain ⟨htag, hn⟩ := hv
  simp [encode, List.append_assoc, parse, readLen_encode _ _ hn, htag, hn]

end Submission.DerTlv
