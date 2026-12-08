import Bench.Spec.Leb128

namespace Submission.Leb128
open Bench.Leb128

/-- Decode at most `k` bytes of minimal LEB128 (no range check). -/
def go : Nat → List UInt8 → Option (Nat × List UInt8)
  | 0, _ => none
  | _ + 1, [] => none
  | k + 1, b :: bs =>
    if b.toNat < 128 then some (b.toNat, bs)
    else
      match go k bs with
      | some (m, r) => if m = 0 then none else some (b.toNat - 128 + 128 * m, r)
      | none => none

def parse (inp : List UInt8) : Option (T × List UInt8) :=
  match go 10 inp with
  | some (v, r) => if v < 2 ^ 64 then some (v, r) else none
  | none => none

theorem encode_lt {n : Nat} (h : n < 128) : encode n = [UInt8.ofNat n] := by
  rw [encode]; simp [h]

theorem encode_ge {n : Nat} (h : ¬ n < 128) :
    encode n = UInt8.ofNat (n % 128 + 128) :: encode (n / 128) := by
  rw [encode]; simp [h]

theorem ofNat_toNat' (b : UInt8) : UInt8.ofNat b.toNat = b := by
  apply UInt8.toNat_inj.mp
  simp

theorem go_sound : ∀ (k : Nat) {inp r : List UInt8} {v : Nat},
    go k inp = some (v, r) → inp = encode v ++ r := by
  intro k
  induction k with
  | zero => intro inp r v h; simp [go] at h
  | succ k ih =>
    intro inp r v h
    match inp with
    | [] => simp [go] at h
    | b :: bs =>
      simp only [go] at h
      by_cases hb : b.toNat < 128
      · simp [hb] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [encode_lt hb, ofNat_toNat']; rfl
      · simp only [hb, ite_false] at h
        split at h
        · rename_i m r' hgo
          by_cases hm : m = 0
          · simp [hm] at h
          · simp [hm] at h
            obtain ⟨rfl, rfl⟩ := h
            have hbs := ih hgo
            have hb' := b.toNat_lt
            rw [encode_ge (by omega)]
            have h1 : (b.toNat - 128 + 128 * m) % 128 + 128 = b.toNat := by omega
            have h2 : (b.toNat - 128 + 128 * m) / 128 = m := by omega
            rw [h1, h2, ofNat_toNat', hbs]; rfl
        · simp at h

theorem go_complete : ∀ (k : Nat) {n : Nat} (rest : List UInt8),
    n < 128 ^ (k + 1) → go (k + 1) (encode n ++ rest) = some (n, rest) := by
  intro k
  induction k with
  | zero =>
    intro n rest h
    have hn : n < 128 := by simpa using h
    rw [encode_lt hn]
    simp [go]
    have : n % 256 = n := Nat.mod_eq_of_lt (by omega)
    simp [this, hn]
    omega
  | succ k ih =>
    intro n rest h
    by_cases hn : n < 128
    · rw [encode_lt hn]
      simp [go]
      have : n % 256 = n := Nat.mod_eq_of_lt (by omega)
      simp [this, hn]
    · rw [encode_ge hn]
      have hlt : n / 128 < 128 ^ (k + 1) := by
        rw [Nat.pow_succ] at h
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h)
      have hb : (UInt8.ofNat (n % 128 + 128)).toNat = n % 128 + 128 := by
        simp; omega
      simp only [List.cons_append, go, hb]
      rw [ih rest hlt]
      have hm : ¬ n / 128 = 0 := by omega
      have hc : ¬ n % 128 + 128 < 128 := by omega
      have he : n % 128 + 128 - 128 + 128 * (n / 128) = n := by omega
      simp only [hc, hm, ite_false, he]

theorem parse_sound {inp rest : List UInt8} {v : T}
    (h : parse inp = some (v, rest)) : Valid v ∧ inp = encode v ++ rest := by
  unfold parse at h
  split at h
  · rename_i v' r' hgo
    by_cases hv : v' < 2 ^ 64
    · simp [hv] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hv, go_sound 10 hgo⟩
    · simp [hv] at h
  · simp at h

theorem parse_complete {v : T} (rest : List UInt8) (hv : Valid v) :
    parse (encode v ++ rest) = some (v, rest) := by
  unfold parse
  have hv' : v < 128 ^ (9 + 1) := Nat.lt_of_lt_of_le hv (by decide)
  rw [show (10:Nat) = 9 + 1 from rfl, go_complete 9 rest hv']
  simp [show v < 2 ^ 64 from hv]

end Submission.Leb128
