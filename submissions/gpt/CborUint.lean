import Bench.Spec.CborUint

namespace Submission.CborUint
open Bench.CborUint

private def fromBytes (bs : List UInt8) : Nat :=
  bs.foldl (fun acc b => acc * 256 + b.toNat) 0

private theorem fromBytes_snoc (bs : List UInt8) (b : UInt8) :
    fromBytes (bs ++ [b]) = fromBytes bs * 256 + b.toNat := by
  simp [fromBytes, List.foldl_append]

private theorem fromBytes_be (k n : Nat) (h : n < 256 ^ k) :
    fromBytes (Bench.be k n) = n := by
  induction k generalizing n with
  | zero =>
    have hn : n = 0 := by simpa using h
    subst n
    rfl
  | succ k ih =>
    have hq : n / 256 < 256 ^ k := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 256)).2
      simpa only [Nat.pow_succ] using h
    rw [Bench.be, fromBytes_snoc, ih _ hq]
    change n / 256 * 256 + (n % 256) % 256 = n
    omega

private theorem be_length (k n : Nat) : (Bench.be k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [Bench.be, ih]

private theorem read_be (k n : Nat) (rest : List UInt8) (h : n < 256 ^ k) :
    fromBytes ((Bench.be k n ++ rest).take k) = n := by
  have ht : (Bench.be k n ++ rest).take k = Bench.be k n := by
    simpa only [be_length] using (List.take_left (l₁ := Bench.be k n) (l₂ := rest))
  rw [ht, fromBytes_be _ _ h]

private def candidate : List UInt8 → Nat
  | [] => 0
  | b :: bs =>
    let tag := b.toNat
    if tag < 24 then tag
    else if tag = 24 then fromBytes (bs.take 1)
    else if tag = 25 then fromBytes (bs.take 2)
    else if tag = 26 then fromBytes (bs.take 4)
    else if tag = 27 then fromBytes (bs.take 8)
    else 0

def parse (inp : List UInt8) : Option (T × List UInt8) :=
  let n := candidate inp
  let bytes := encode n
  if n < 2 ^ 64 ∧ inp.take bytes.length = bytes then
    some (n, inp.drop bytes.length)
  else none

private theorem candidate_encode (v : T) (rest : List UInt8) (hv : Valid v) :
    candidate (encode v ++ rest) = v := by
  unfold encode
  split
  · rename_i h
    have hb : (UInt8.ofNat v).toNat = v := by
      change v % 256 = v
      exact Nat.mod_eq_of_lt (Nat.lt_trans h (by decide : 24 < 256))
    simp [candidate, hb, h]
  · split
    · rename_i h
      exact read_be 1 v rest h
    · split
      · rename_i h
        exact read_be 2 v rest h
      · split
        · rename_i h
          exact read_be 4 v rest h
        · exact read_be 8 v rest hv

theorem parse_sound {inp rest : List UInt8} {v : T}
    (h : parse inp = some (v, rest)) : Valid v ∧ inp = encode v ++ rest := by
  simp only [parse] at h
  split at h
  · rename_i hc
    cases h
    obtain ⟨hv, hp⟩ := hc
    refine ⟨hv, ?_⟩
    exact (List.take_append_drop (encode (candidate inp)).length inp).symm.trans
      (congrArg (fun xs => xs ++ inp.drop (encode (candidate inp)).length) hp)
  · contradiction

theorem parse_complete {v : T} (rest : List UInt8) (hv : Valid v) :
    parse (encode v ++ rest) = some (v, rest) := by
  have bound : v < 2 ^ 64 := hv
  simp [parse, candidate_encode v rest hv, bound]

end Submission.CborUint
