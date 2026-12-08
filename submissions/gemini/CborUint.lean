import Bench.Spec.CborUint

namespace Submission.CborUint
open Bench.CborUint

private def parseBEAux : Nat → Nat → List UInt8 → Option (Nat × List UInt8)
  | 0, acc, inp => some (acc, inp)
  | k + 1, acc, b :: bs => parseBEAux k (acc * 256 + b.toNat) bs
  | _ + 1, _, [] => none

private def parseBE (k : Nat) (inp : List UInt8) : Option (Nat × List UInt8) :=
  parseBEAux k 0 inp

def parse : List UInt8 → Option (T × List UInt8)
  | [] => none
  | b :: rest =>
    if b.toNat < 24 then
      some (b.toNat, rest)
    else if b = 0x18 then
      match parseBE 1 rest with
      | some (n, rest') => if 24 ≤ n then some (n, rest') else none
      | none => none
    else if b = 0x19 then
      match parseBE 2 rest with
      | some (n, rest') => if 2 ^ 8 ≤ n then some (n, rest') else none
      | none => none
    else if b = 0x1a then
      match parseBE 4 rest with
      | some (n, rest') => if 2 ^ 16 ≤ n then some (n, rest') else none
      | none => none
    else if b = 0x1b then
      match parseBE 8 rest with
      | some (n, rest') => if 2 ^ 32 ≤ n then some (n, rest') else none
      | none => none
    else
      none

private theorem uint8_toNat_ofNat_lt {n : Nat} (h : n < 256) : (UInt8.ofNat n).toNat = n := by
  simp only [UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt h

private theorem be_cons (k : Nat) (b : UInt8) {m : Nat} (hm : m < 256 ^ k) :
    Bench.be (k + 1) (b.toNat * 256 ^ k + m) = b :: Bench.be k m := by
  induction k generalizing m with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0
    simp only [Bench.be, Nat.pow_zero, Nat.mul_one, Nat.add_zero, List.nil_append]
    have hb : b.toNat < 256 := b.toNat_lt
    rw [Nat.mod_eq_of_lt hb, UInt8.ofNat_toNat]
  | succ k ih =>
    have hpow : 256 ^ (k + 1) = 256 ^ k * 256 := Nat.pow_succ 256 k
    have hrew : b.toNat * 256 ^ (k + 1) + m = m + (b.toNat * 256 ^ k) * 256 := by
      rw [hpow, ← Nat.mul_assoc, Nat.add_comm]
    have hdiv : (b.toNat * 256 ^ (k + 1) + m) / 256 = b.toNat * 256 ^ k + m / 256 := by
      rw [hrew, Nat.add_mul_div_right _ _ (by omega), Nat.add_comm]
    have hmod : (b.toNat * 256 ^ (k + 1) + m) % 256 = m % 256 := by
      rw [hrew, Nat.add_mul_mod_self_right]
    have hmdiv : m / 256 < 256 ^ k := by
      rw [hpow] at hm
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hm)
    calc Bench.be (k + 1 + 1) (b.toNat * 256 ^ (k + 1) + m)
        = Bench.be (k + 1) ((b.toNat * 256 ^ (k + 1) + m) / 256) ++
          [UInt8.ofNat ((b.toNat * 256 ^ (k + 1) + m) % 256)] := rfl
      _ = Bench.be (k + 1) (b.toNat * 256 ^ k + m / 256) ++ [UInt8.ofNat (m % 256)] := by
          rw [hdiv, hmod]
      _ = (b :: Bench.be k (m / 256)) ++ [UInt8.ofNat (m % 256)] := by
          rw [ih hmdiv]
      _ = b :: (Bench.be k (m / 256) ++ [UInt8.ofNat (m % 256)]) := List.cons_append
      _ = b :: Bench.be (k + 1) m := rfl

private theorem parseBEAux_sound {k acc v : Nat} {inp rest : List UInt8}
    (h : parseBEAux k acc inp = some (v, rest)) :
    ∃ m, m < 256 ^ k ∧ v = acc * 256 ^ k + m ∧ inp = Bench.be k m ++ rest := by
  induction k generalizing acc inp with
  | zero =>
    simp only [parseBEAux, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨0, by simp, by simp, by simp [Bench.be]⟩
  | succ k ih =>
    cases inp with
    | nil => simp [parseBEAux] at h
    | cons b bs =>
      simp only [parseBEAux] at h
      obtain ⟨m, hm, hv, hbs⟩ := ih h
      refine ⟨b.toNat * 256 ^ k + m, ?_, ?_, ?_⟩
      · have hb : b.toNat + 1 ≤ 256 := b.toNat_lt
        have h1 : (b.toNat + 1) * 256 ^ k ≤ 256 * 256 ^ k :=
          Nat.mul_le_mul_right (256 ^ k) hb
        rw [Nat.add_mul, Nat.one_mul] at h1
        rw [Nat.pow_succ, Nat.mul_comm (256 ^ k) 256]
        omega
      · rw [hv, Nat.pow_succ, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 256 (256 ^ k), Nat.add_assoc]
      · rw [be_cons k b hm, List.cons_append, hbs]

private theorem parseBE_sound {k v : Nat} {inp rest : List UInt8}
    (h : parseBE k inp = some (v, rest)) :
    v < 256 ^ k ∧ inp = Bench.be k v ++ rest := by
  obtain ⟨m, hm, hv, hinp⟩ := parseBEAux_sound h
  simp only [Nat.zero_mul, Nat.zero_add] at hv
  subst hv
  exact ⟨hm, hinp⟩

private theorem parseBEAux_complete (k acc : Nat) {n : Nat} (hn : n < 256 ^ k) (rest : List UInt8) :
    parseBEAux k acc (Bench.be k n ++ rest) = some (acc * 256 ^ k + n, rest) := by
  induction k generalizing acc n with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0
    simp [Bench.be, parseBEAux]
  | succ k ih =>
    have hpow : 256 ^ (k + 1) = 256 ^ k * 256 := Nat.pow_succ 256 k
    have hpow_pos : 0 < 256 ^ k := Nat.pow_pos (by omega)
    let q := n / 256 ^ k
    let m := n % 256 ^ k
    have hq : q < 256 := by
      exact Nat.div_lt_of_lt_mul (hpow ▸ hn)
    have hm : m < 256 ^ k := Nat.mod_lt n hpow_pos
    let b := UInt8.ofNat q
    have hb : b.toNat = q := uint8_toNat_ofNat_lt hq
    have hnm : n = b.toNat * 256 ^ k + m := by
      rw [hb]
      have hdm := Nat.div_add_mod n (256 ^ k)
      rw [Nat.mul_comm] at hdm
      exact hdm.symm
    have hbe : Bench.be (k + 1) n = b :: Bench.be k m := by
      rw [hnm]
      exact be_cons k b hm
    rw [hbe, List.cons_append]
    simp only [parseBEAux]
    rw [ih (acc * 256 + b.toNat) hm]
    congr 2
    rw [hnm, hpow, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 256 (256 ^ k), Nat.add_assoc]

private theorem parseBE_complete (k : Nat) {n : Nat} (hn : n < 256 ^ k) (rest : List UInt8) :
    parseBE k (Bench.be k n ++ rest) = some (n, rest) := by
  unfold parseBE
  rw [parseBEAux_complete k 0 hn rest]
  simp

private theorem pow256_1 : 256 ^ 1 = 2 ^ 8 := by decide
private theorem pow256_2 : 256 ^ 2 = 2 ^ 16 := by decide
private theorem pow256_4 : 256 ^ 4 = 2 ^ 32 := by decide
private theorem pow256_8 : 256 ^ 8 = 2 ^ 64 := by decide

theorem parse_sound {inp rest : List UInt8} {v : T}
    (h : parse inp = some (v, rest)) : Valid v ∧ inp = encode v ++ rest := by
  cases inp with
  | nil => simp [parse] at h
  | cons b bs =>
    simp only [parse] at h
    by_cases h24 : b.toNat < 24
    · simp only [h24, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨Nat.lt_trans h24 (by decide), ?_⟩
      simp only [encode, h24, ↓reduceIte, UInt8.ofNat_toNat, List.cons_append, List.nil_append]
    · simp only [h24, ↓reduceIte] at h
      by_cases hb18 : b = 0x18
      · subst hb18
        simp only [↓reduceIte] at h
        cases hp : parseBE 1 bs with
        | none => simp [hp] at h
        | some p =>
          rcases p with ⟨n, r⟩
          simp only [hp] at h
          by_cases hmin : 24 ≤ n
          · simp only [hmin, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            obtain ⟨hmax, hbs⟩ := parseBE_sound hp
            rw [pow256_1] at hmax
            have hnot24 : ¬ n < 24 := Nat.not_lt.mpr hmin
            refine ⟨Nat.lt_trans hmax (by decide), ?_⟩
            simp only [encode, hnot24, hmax, ↓reduceIte, List.cons_append, hbs]
          · simp [hmin] at h
      · simp only [hb18, ↓reduceIte] at h
        by_cases hb19 : b = 0x19
        · subst hb19
          simp only [↓reduceIte] at h
          cases hp : parseBE 2 bs with
          | none => simp [hp] at h
          | some p =>
            rcases p with ⟨n, r⟩
            simp only [hp] at h
            by_cases hmin : 2 ^ 8 ≤ n
            · simp only [hmin, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              obtain ⟨hmax, hbs⟩ := parseBE_sound hp
              rw [pow256_2] at hmax
              have hnot8 : ¬ n < 2 ^ 8 := Nat.not_lt.mpr hmin
              have hnot24 : ¬ n < 24 := Nat.not_lt.mpr (Nat.le_trans (by decide) hmin)
              refine ⟨Nat.lt_trans hmax (by decide), ?_⟩
              simp only [encode, hnot24, hnot8, hmax, ↓reduceIte, List.cons_append, hbs]
            · simp [hmin] at h
        · simp only [hb19, ↓reduceIte] at h
          by_cases hb1a : b = 0x1a
          · subst hb1a
            simp only [↓reduceIte] at h
            cases hp : parseBE 4 bs with
            | none => simp [hp] at h
            | some p =>
              rcases p with ⟨n, r⟩
              simp only [hp] at h
              by_cases hmin : 2 ^ 16 ≤ n
              · simp only [hmin, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                obtain ⟨hmax, hbs⟩ := parseBE_sound hp
                rw [pow256_4] at hmax
                have hnot16 : ¬ n < 2 ^ 16 := Nat.not_lt.mpr hmin
                have hnot8 : ¬ n < 2 ^ 8 := Nat.not_lt.mpr (Nat.le_trans (by decide) hmin)
                have hnot24 : ¬ n < 24 := Nat.not_lt.mpr (Nat.le_trans (by decide) hmin)
                refine ⟨Nat.lt_trans hmax (by decide), ?_⟩
                simp only [encode, hnot24, hnot8, hnot16, hmax, ↓reduceIte, List.cons_append, hbs]
              · simp [hmin] at h
          · simp only [hb1a, ↓reduceIte] at h
            by_cases hb1b : b = 0x1b
            · subst hb1b
              simp only [↓reduceIte] at h
              cases hp : parseBE 8 bs with
              | none => simp [hp] at h
              | some p =>
                rcases p with ⟨n, r⟩
                simp only [hp] at h
                by_cases hmin : 2 ^ 32 ≤ n
                · simp only [hmin, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  obtain ⟨hmax, hbs⟩ := parseBE_sound hp
                  rw [pow256_8] at hmax
                  have hnot32 : ¬ n < 2 ^ 32 := Nat.not_lt.mpr hmin
                  have hnot16 : ¬ n < 2 ^ 16 := Nat.not_lt.mpr (Nat.le_trans (by decide) hmin)
                  have hnot8 : ¬ n < 2 ^ 8 := Nat.not_lt.mpr (Nat.le_trans (by decide) hmin)
                  have hnot24 : ¬ n < 24 := Nat.not_lt.mpr (Nat.le_trans (by decide) hmin)
                  refine ⟨hmax, ?_⟩
                  simp only [encode, hnot24, hnot8, hnot16, hnot32, ↓reduceIte, List.cons_append, hbs]
                · simp [hmin] at h
            · simp [hb1b] at h

theorem parse_complete {v : T} (rest : List UInt8) (hv : Valid v) :
    parse (encode v ++ rest) = some (v, rest) := by
  simp only [Valid] at hv
  by_cases h24 : v < 24
  · simp only [encode, h24, ↓reduceIte, List.cons_append, List.nil_append, parse]
    have hto : (UInt8.ofNat v).toNat = v := uint8_toNat_ofNat_lt (Nat.lt_trans h24 (by decide))
    simp [hto, h24]
  · by_cases h8 : v < 2 ^ 8
    · simp only [encode, h24, h8, ↓reduceIte, List.cons_append, parse]
      have hbe : parseBE 1 (Bench.be 1 v ++ rest) = some (v, rest) :=
        parseBE_complete 1 (pow256_1 ▸ h8) rest
      have hmin : 24 ≤ v := Nat.le_of_not_lt h24
      simp [hbe, hmin]
    · by_cases h16 : v < 2 ^ 16
      · simp only [encode, h24, h8, h16, ↓reduceIte, List.cons_append, parse]
        have hne18 : (0x19 : UInt8) ≠ 0x18 := by decide
        have hbe : parseBE 2 (Bench.be 2 v ++ rest) = some (v, rest) :=
          parseBE_complete 2 (pow256_2 ▸ h16) rest
        have hmin : 2 ^ 8 ≤ v := Nat.le_of_not_lt h8
        simp [hne18, hbe, hmin]
      · by_cases h32 : v < 2 ^ 32
        · simp only [encode, h24, h8, h16, h32, ↓reduceIte, List.cons_append, parse]
          have hne18 : (0x1a : UInt8) ≠ 0x18 := by decide
          have hne19 : (0x1a : UInt8) ≠ 0x19 := by decide
          have hbe : parseBE 4 (Bench.be 4 v ++ rest) = some (v, rest) :=
            parseBE_complete 4 (pow256_4 ▸ h32) rest
          have hmin : 2 ^ 16 ≤ v := Nat.le_of_not_lt h16
          simp [hne18, hne19, hbe, hmin]
        · simp only [encode, h24, h8, h16, h32, ↓reduceIte, List.cons_append, parse]
          have hne18 : (0x1b : UInt8) ≠ 0x18 := by decide
          have hne19 : (0x1b : UInt8) ≠ 0x19 := by decide
          have hne1a : (0x1b : UInt8) ≠ 0x1a := by decide
          have hbe : parseBE 8 (Bench.be 8 v ++ rest) = some (v, rest) :=
            parseBE_complete 8 (pow256_8 ▸ hv) rest
          have hmin : 2 ^ 32 ≤ v := Nat.le_of_not_lt h32
          simp [hne18, hne19, hne1a, hbe, hmin]

end Submission.CborUint
