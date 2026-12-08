import Bench.Spec.LenPrefix16

namespace Submission.LenPrefix16
open Bench.LenPrefix16

def parse : List UInt8 → Option (T × List UInt8)
  | hi :: lo :: tl =>
    let n := hi.toNat * 256 + lo.toNat
    if n ≤ tl.length then some (tl.take n, tl.drop n) else none
  | _ => none

theorem be_two (n : Nat) :
    Bench.be 2 n = [UInt8.ofNat (n / 256 % 256), UInt8.ofNat (n % 256)] := by
  simp [Bench.be]

theorem toNat_lt (x : UInt8) : x.toNat < 256 := x.toNat_lt

theorem ofNat_toNat' (x : UInt8) : UInt8.ofNat x.toNat = x := by
  simp

theorem hi_eq (hi lo : UInt8) :
    UInt8.ofNat ((hi.toNat * 256 + lo.toNat) / 256 % 256) = hi := by
  have h1 := toNat_lt hi
  have h2 := toNat_lt lo
  have : (hi.toNat * 256 + lo.toNat) / 256 = hi.toNat := by omega
  rw [this, Nat.mod_eq_of_lt h1, ofNat_toNat']

theorem lo_eq (hi lo : UInt8) :
    UInt8.ofNat ((hi.toNat * 256 + lo.toNat) % 256) = lo := by
  have h2 := toNat_lt lo
  have : (hi.toNat * 256 + lo.toNat) % 256 = lo.toNat := by omega
  rw [this, ofNat_toNat']

theorem parse_sound {inp rest : List UInt8} {v : T}
    (h : parse inp = some (v, rest)) : Valid v ∧ inp = encode v ++ rest := by
  match inp, h with
  | hi :: lo :: tl, h =>
    simp only [parse] at h
    split at h
    · rename_i hn
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have h1 := toNat_lt hi
      have h2 := toNat_lt lo
      have hlen : (tl.take (hi.toNat * 256 + lo.toNat)).length
          = hi.toNat * 256 + lo.toNat := by
        simp [List.length_take]; omega
      refine ⟨?_, ?_⟩
      · unfold Valid; omega
      · unfold encode
        rw [hlen, be_two, hi_eq, lo_eq]
        simp [List.take_append_drop]
    · exact absurd h (by simp)

theorem parse_complete {v : T} (rest : List UInt8) (hv : Valid v) :
    parse (encode v ++ rest) = some (v, rest) := by
  unfold Valid at hv
  unfold encode
  rw [be_two]
  simp only [List.cons_append, List.nil_append, parse]
  have e1 : (UInt8.ofNat (v.length / 256 % 256)).toNat = v.length / 256 % 256 := by
    simp
  have e2 : (UInt8.ofNat (v.length % 256)).toNat = v.length % 256 := by
    simp
  have hn : (UInt8.ofNat (v.length / 256 % 256)).toNat * 256
      + (UInt8.ofNat (v.length % 256)).toNat = v.length := by
    rw [e1, e2]; omega
  rw [hn]
  simp

end Submission.LenPrefix16
