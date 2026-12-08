import Bench.Spec.DerInteger

namespace Submission.DerInteger
open Bench.DerInteger

private def takeExact : Nat → List UInt8 → Option (List UInt8 × List UInt8)
  | 0, xs => some ([], xs)
  | _ + 1, [] => none
  | n + 1, x :: xs =>
    match takeExact n xs with
    | none => none
    | some (ys, rest) => some (x :: ys, rest)

private def isMinimal : List UInt8 → Bool
  | [] => false
  | [_] => true
  | b1 :: b2 :: _ =>
    !(b1 == 0x00 && b2.toNat < 128) && !(b1 == 0xff && b2.toNat ≥ 128)

private def fromTwosByte (b : UInt8) : Int :=
  if b.toNat < 128 then (b.toNat : Int) else (b.toNat : Int) - 256

private def fromTwosAux (acc : Int) : List UInt8 → Int
  | [] => acc
  | b :: rest => fromTwosAux (acc * 256 + (b.toNat : Int)) rest

private def decodeTwos : List UInt8 → Int
  | [] => 0
  | b :: rest => fromTwosAux (fromTwosByte b) rest

def parse : List UInt8 → Option (T × List UInt8)
  | 0x02 :: lenByte :: rest =>
    let len := lenByte.toNat
    if 1 ≤ len ∧ len ≤ 126 then
      match takeExact len rest with
      | some (bs, rem) =>
        if isMinimal bs then
          some (decodeTwos bs, rem)
        else
          none
      | none => none
    else
      none
  | _ => none

private theorem uint8_toNat_ofNat_lt {n : Nat} (h : n < 256) :
    (UInt8.ofNat n).toNat = n := by
  have hmod : n % 256 = n := Nat.mod_eq_of_lt h
  simp [hmod]

private theorem takeExact_sound :
    ∀ {n : Nat} {xs ys rem : List UInt8},
      takeExact n xs = some (ys, rem) → ys.length = n ∧ xs = ys ++ rem
  | 0, xs, ys, rem, h => by
    simp [takeExact] at h
    rcases h with ⟨rfl, rfl⟩
    simp
  | n + 1, [], ys, rem, h => by
    simp [takeExact] at h
  | n + 1, x :: xs, ys, rem, h => by
    simp [takeExact] at h
    split at h
    · contradiction
    · rename_i ys' rem' hrec
      simp at h
      rcases h with ⟨rfl, rfl⟩
      have ⟨hlen, heq⟩ := takeExact_sound hrec
      exact ⟨by simp [hlen], by simp [heq]⟩

private theorem takeExact_append :
    ∀ (ys rem : List UInt8), takeExact ys.length (ys ++ rem) = some (ys, rem)
  | [], rem => by simp [takeExact]
  | y :: ys, rem => by
    simp [takeExact, takeExact_append ys rem]

private theorem fromTwosAux_append (acc : Int) (xs ys : List UInt8) :
    fromTwosAux acc (xs ++ ys) = fromTwosAux (fromTwosAux acc xs) ys := by
  induction xs generalizing acc with
  | nil => rfl
  | cons b xs ih =>
    simp [fromTwosAux, ih]

private theorem fromTwosAux_snoc (acc : Int) (xs : List UInt8) (b : UInt8) :
    fromTwosAux acc (xs ++ [b]) = fromTwosAux acc xs * 256 + (b.toNat : Int) := by
  rw [fromTwosAux_append]
  rfl

private theorem decodeTwos_snoc (xs : List UInt8) (hxs : xs ≠ []) (b : UInt8) :
    decodeTwos (xs ++ [b]) = decodeTwos xs * 256 + (b.toNat : Int) := by
  cases xs with
  | nil => contradiction
  | cons x xs' =>
    simp [decodeTwos, fromTwosAux_snoc]

private theorem int_pow_pos (k : Nat) : (0 : Int) < (2 : Int) ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Int.pow_succ]
    omega

private theorem int_pow_mono {a b : Nat} (h : a ≤ b) : (2 : Int) ^ a ≤ (2 : Int) ^ b := by
  induction h with
  | refl => exact Int.le_refl _
  | @step m _ ih =>
    rw [Int.pow_succ]
    have hpos := int_pow_pos m
    omega

private theorem fromTwosAux_bounds (acc A : Int) (xs : List UInt8)
    (hlo : -A ≤ acc) (hhi : acc < A) :
    -(A * (256 : Int) ^ xs.length) ≤ fromTwosAux acc xs ∧
      fromTwosAux acc xs < A * (256 : Int) ^ xs.length := by
  induction xs generalizing acc A with
  | nil =>
    simp [fromTwosAux]
    exact ⟨hlo, hhi⟩
  | cons b xs ih =>
    have hb : b.toNat < 256 := b.toNat_lt
    have hlo' : -(A * 256) ≤ acc * 256 + (b.toNat : Int) := by omega
    have hhi' : acc * 256 + (b.toNat : Int) < A * 256 := by omega
    have ⟨h1, h2⟩ := ih (acc * 256 + (b.toNat : Int)) (A * 256) hlo' hhi'
    have hpow : (A * 256) * (256 : Int) ^ xs.length = A * (256 : Int) ^ (xs.length + 1) := by
      rw [Int.pow_succ, Int.mul_assoc]
      congr 1
      rw [Int.mul_comm]
    simp only [fromTwosAux, List.length_cons]
    rw [← hpow]
    exact ⟨h1, h2⟩

private theorem pow2_7_mul_256_pow (k : Nat) :
    (128 : Int) * (256 : Int) ^ k = (2 : Int) ^ (7 + 8 * k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    calc (128 : Int) * (256 : Int) ^ (k + 1)
        = (128 : Int) * ((256 : Int) ^ k * 256) := by rw [Int.pow_succ]
      _ = ((128 : Int) * (256 : Int) ^ k) * 256 := by rw [← Int.mul_assoc]
      _ = (2 : Int) ^ (7 + 8 * k) * (2 : Int) ^ 8 := by rw [ih]; rfl
      _ = (2 : Int) ^ ((7 + 8 * k) + 8) := by rw [← Int.pow_add]
      _ = (2 : Int) ^ (7 + 8 * (k + 1)) := by rfl

private theorem decodeTwos_valid (bs : List UInt8) (hne : bs ≠ []) (hlen : bs.length ≤ 126) :
    Valid (decodeTwos bs) := by
  cases bs with
  | nil => contradiction
  | cons b rest =>
    have hb : b.toNat < 256 := b.toNat_lt
    have hlo : -(128 : Int) ≤ fromTwosByte b := by
      unfold fromTwosByte; split <;> omega
    have hhi : fromTwosByte b < (128 : Int) := by
      unfold fromTwosByte; split <;> omega
    have ⟨h1, h2⟩ := fromTwosAux_bounds (fromTwosByte b) 128 rest hlo hhi
    rw [pow2_7_mul_256_pow] at h1 h2
    have hle : 7 + 8 * rest.length ≤ 1007 := by
      simp at hlen; omega
    have hmono : (2 : Int) ^ (7 + 8 * rest.length) ≤ (2 : Int) ^ 1007 :=
      int_pow_mono hle
    exact ⟨Int.le_trans (Int.neg_le_neg hmono) h1, Int.lt_of_lt_of_le h2 hmono⟩

private theorem fromTwosAux_ge (acc : Int) (xs : List UInt8) (h : 128 ≤ acc) :
    128 ≤ fromTwosAux acc xs := by
  induction xs generalizing acc with
  | nil => exact h
  | cons b xs ih =>
    apply ih
    omega

private theorem fromTwosAux_lt (acc : Int) (xs : List UInt8) (h : acc < -128) :
    fromTwosAux acc xs < -128 := by
  induction xs generalizing acc with
  | nil => exact h
  | cons b xs ih =>
    have hb : b.toNat < 256 := b.toNat_lt
    apply ih
    omega

private theorem decodeTwos_not_single (b1 b2 : UInt8) (xs : List UInt8)
    (hm : isMinimal (b1 :: b2 :: xs) = true) :
    ¬ (-128 ≤ decodeTwos (b1 :: b2 :: xs) ∧ decodeTwos (b1 :: b2 :: xs) < 128) := by
  have hb1 : b1.toNat < 256 := b1.toNat_lt
  have hb2 : b2.toNat < 256 := b2.toNat_lt
  simp only [isMinimal, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    beq_eq_false_iff_ne, decide_eq_false_iff_not] at hm
  have h00 : ¬ (b1 = 0x00 ∧ b2.toNat < 128) := by
    intro ⟨h1, h2⟩
    rcases hm.1 with h | h
    · exact h h1
    · exact h h2
  have hff : ¬ (b1 = 0xff ∧ b2.toNat ≥ 128) := by
    intro ⟨h1, h2⟩
    rcases hm.2 with h | h
    · exact h h1
    · exact h h2
  have hstep : 128 ≤ fromTwosByte b1 * 256 + (b2.toNat : Int) ∨
      fromTwosByte b1 * 256 + (b2.toNat : Int) < -128 := by
    unfold fromTwosByte
    split
    · rename_i hlt
      by_cases hz : b1.toNat = 0
      · have hb1eq : b1 = 0x00 := by
          apply UInt8.eq_of_toBitVec_eq
          apply BitVec.eq_of_toNat_eq
          simpa using hz
        have : ¬ (b2.toNat < 128) := fun h => h00 ⟨hb1eq, h⟩
        omega
      · omega
    · rename_i hge
      by_cases h255 : b1.toNat = 255
      · have hb1eq : b1 = 0xff := by
          apply UInt8.eq_of_toBitVec_eq
          apply BitVec.eq_of_toNat_eq
          simpa using h255
        have : ¬ (b2.toNat ≥ 128) := fun h => hff ⟨hb1eq, h⟩
        omega
      · omega
  simp only [decodeTwos, fromTwosAux]
  rcases hstep with h1 | h2
  · have := fromTwosAux_ge _ xs h1
    omega
  · have := fromTwosAux_lt _ xs h2
    omega

private theorem uint8_ofNat_mod (b : UInt8) :
    UInt8.ofNat ((fromTwosByte b) % 256).toNat = b := by
  have hb : b.toNat < 256 := b.toNat_lt
  have hmod : ((fromTwosByte b) % 256).toNat = b.toNat := by
    unfold fromTwosByte
    split <;> omega
  rw [hmod]
  exact UInt8.ofNat_toNat

private theorem list_snoc_cases {α : Type} (xs : List α) :
    xs = [] ∨ ∃ init last, xs = init ++ [last] := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    rcases ih with rfl | ⟨init, last, rfl⟩
    · exact Or.inr ⟨[], x, rfl⟩
    · exact Or.inr ⟨x :: init, last, rfl⟩

private theorem twos_decodeTwos_aux :
    ∀ (n : Nat) (bs : List UInt8), bs.length = n → isMinimal bs = true →
      twos (decodeTwos bs) = bs
  | 0, bs, hlen, hm => by
    cases bs with
    | nil => simp [isMinimal] at hm
    | cons _ _ => simp at hlen
  | n + 1, bs, hlen, hm => by
    rcases list_snoc_cases bs with rfl | ⟨init, last, rfl⟩
    · simp at hlen
    · cases init with
      | nil =>
        simp only [List.nil_append, decodeTwos, fromTwosAux]
        have hb : last.toNat < 256 := last.toNat_lt
        have hrange : -128 ≤ fromTwosByte last ∧ fromTwosByte last < 128 := by
          unfold fromTwosByte; split <;> omega
        rw [twos]
        split
        · rw [uint8_ofNat_mod]
        · contradiction
      | cons b1 rest =>
        have hmin_init : isMinimal (b1 :: rest) = true := by
          cases rest with
          | nil => rfl
          | cons b2 rest' =>
            simpa [isMinimal] using hm
        have hne : b1 :: rest ≠ [] := List.cons_ne_nil _ _
        have hnot : ¬ (-128 ≤ decodeTwos (b1 :: rest ++ [last]) ∧
            decodeTwos (b1 :: rest ++ [last]) < 128) := by
          cases rest with
          | nil =>
            simpa using decodeTwos_not_single b1 last [] hm
          | cons b2 rest' =>
            simpa using decodeTwos_not_single b1 b2 (rest' ++ [last]) hm
        have hlen_init : (b1 :: rest).length = n := by
          simp at hlen
          omega
        rw [twos]
        split
        · contradiction
        · rw [decodeTwos_snoc (b1 :: rest) hne last]
          have hlast : last.toNat < 256 := last.toNat_lt
          have hdiv : (decodeTwos (b1 :: rest) * 256 + (last.toNat : Int)) / 256 =
              decodeTwos (b1 :: rest) := by omega
          have hmod : ((decodeTwos (b1 :: rest) * 256 + (last.toNat : Int)) % 256).toNat =
              last.toNat := by omega
          rw [hdiv, hmod, UInt8.ofNat_toNat, twos_decodeTwos_aux n (b1 :: rest) hlen_init hmin_init]

private theorem twos_decodeTwos (bs : List UInt8) (hm : isMinimal bs = true) :
    twos (decodeTwos bs) = bs :=
  twos_decodeTwos_aux bs.length bs rfl hm

private theorem twos_ne_nil (v : Int) : twos v ≠ [] := by
  rw [twos]
  split <;> simp

private theorem twos_length_pos (v : Int) : 1 ≤ (twos v).length := by
  rw [twos]
  split <;> simp

private theorem twos_length_le :
    ∀ (k : Nat) (v : Int),
      -((2 : Int) ^ (7 + 8 * k)) ≤ v → v < (2 : Int) ^ (7 + 8 * k) →
      (twos v).length ≤ k + 1
  | 0, v, hlo, hhi => by
    have h7 : (2 : Int) ^ (7 + 8 * 0) = 128 := by decide
    rw [h7] at hlo hhi
    rw [twos]
    split
    · simp
    · exfalso; exact ‹¬ (-128 ≤ v ∧ v < 128)› ⟨hlo, hhi⟩
  | k + 1, v, hlo, hhi => by
    rw [twos]
    split
    · simp
    · simp only [List.length_append, List.length_singleton]
      have hexp : (2 : Int) ^ (7 + 8 * (k + 1)) = (2 : Int) ^ (7 + 8 * k) * 256 := by
        have h1 : 7 + 8 * (k + 1) = (7 + 8 * k) + 8 := by omega
        have h256 : (256 : Int) = (2 : Int) ^ 8 := by decide
        rw [h1, Int.pow_add, h256]
      rw [hexp] at hlo hhi
      have hlo' : -((2 : Int) ^ (7 + 8 * k)) ≤ v / 256 := by omega
      have hhi' : v / 256 < (2 : Int) ^ (7 + 8 * k) := by omega
      have ih := twos_length_le k (v / 256) hlo' hhi'
      omega

private theorem isMinimal_twos (v : Int) : isMinimal (twos v) = true := by
  induction v using twos.induct with
  | case1 v h =>
    rw [twos]
    split
    · rfl
    · contradiction
  | case2 v h ih =>
    rw [twos]
    split
    · contradiction
    · have hne := twos_ne_nil (v / 256)
      cases hq : twos (v / 256) with
      | nil => exact absurd hq hne
      | cons b1 rest =>
        cases rest with
        | nil =>
          have hqrange : -128 ≤ v / 256 ∧ v / 256 < 128 := by
            by_cases hqr : -128 ≤ v / 256 ∧ v / 256 < 128
            · exact hqr
            · exfalso
              have htw : twos (v / 256) =
                  twos ((v / 256) / 256) ++ [UInt8.ofNat ((v / 256) % 256).toNat] := by
                rw [twos]
                split
                · contradiction
                · rfl
              rw [hq] at htw
              have hlen : 1 = (twos ((v / 256) / 256)).length + 1 := by
                have := congrArg List.length htw
                simpa only [List.length_cons, List.length_nil, List.length_append] using this
              have hpos := twos_length_pos ((v / 256) / 256)
              omega
          have hb1 : b1 = UInt8.ofNat ((v / 256) % 256).toNat := by
            have htw : twos (v / 256) = [UInt8.ofNat ((v / 256) % 256).toNat] := by
              rw [twos]
              split
              · rfl
              · contradiction
            rw [hq] at htw
            exact (List.cons.inj htw).1
          simp only [List.singleton_append, isMinimal, Bool.and_eq_true, Bool.not_eq_true',
            Bool.and_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
          have hqmodlt : ((v / 256) % 256).toNat < 256 := by omega
          have hvmodlt : (v % 256).toNat < 256 := by omega
          have hb1nat : b1.toNat = ((v / 256) % 256).toNat := by
            rw [hb1, uint8_toNat_ofNat_lt hqmodlt]
          have hvmod : (UInt8.ofNat (v % 256).toNat).toNat = (v % 256).toNat :=
            uint8_toNat_ofNat_lt hvmodlt
          constructor
          · by_cases h1 : b1 = 0x00
            · right
              have h0 : b1.toNat = 0 := by rw [h1]; rfl
              rw [hb1nat] at h0
              rw [hvmod]
              omega
            · exact Or.inl h1
          · by_cases h1 : b1 = 0xff
            · right
              have h255 : b1.toNat = 255 := by rw [h1]; rfl
              rw [hb1nat] at h255
              rw [hvmod]
              omega
            · exact Or.inl h1
        | cons b2 rest' =>
          rw [hq] at ih
          simpa [isMinimal] using ih

private theorem decodeTwos_twos (v : Int) : decodeTwos (twos v) = v := by
  induction v using twos.induct with
  | case1 v h =>
    rw [twos]
    split
    · simp only [decodeTwos, fromTwosAux, fromTwosByte]
      have hvmodlt : (v % 256).toNat < 256 := by omega
      rw [uint8_toNat_ofNat_lt hvmodlt]
      split <;> omega
    · contradiction
  | case2 v h ih =>
    rw [twos]
    split
    · contradiction
    · rw [decodeTwos_snoc (twos (v / 256)) (twos_ne_nil (v / 256)), ih]
      have hvmodlt : (v % 256).toNat < 256 := by omega
      rw [uint8_toNat_ofNat_lt hvmodlt]
      omega

theorem parse_sound {inp rest : List UInt8} {v : T}
    (h : parse inp = some (v, rest)) : Valid v ∧ inp = encode v ++ rest := by
  cases inp with
  | nil => simp [parse] at h
  | cons b1 rest1 =>
    cases rest1 with
    | nil => simp [parse] at h
    | cons lenByte rest0 =>
      by_cases hb1 : b1 = 0x02
      · subst hb1
        simp only [parse] at h
        split at h
        · rename_i hlen
          split at h
          · rename_i bs rem htake
            split at h
            · rename_i hmin
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              have ⟨hblen, hrest0⟩ := takeExact_sound htake
              have hne : bs ≠ [] := by
                intro hnil; simp [hnil, isMinimal] at hmin
              have hval : Valid (decodeTwos bs) := decodeTwos_valid bs hne (by omega)
              have htw : twos (decodeTwos bs) = bs := twos_decodeTwos bs hmin
              have hlenEq : UInt8.ofNat bs.length = lenByte := by
                rw [hblen, UInt8.ofNat_toNat]
              refine ⟨hval, ?_⟩
              simp [encode, htw, hlenEq, hrest0]
            · contradiction
          · contradiction
        · contradiction
      · simp [parse, hb1] at h

theorem parse_complete {v : T} (rest : List UInt8) (hv : Valid v) :
    parse (encode v ++ rest) = some (v, rest) := by
  rcases hv with ⟨hlo, hhi⟩
  have hle : (twos v).length ≤ 126 := twos_length_le 125 v hlo hhi
  have hpos : 1 ≤ (twos v).length := twos_length_pos v
  have htoNat : (UInt8.ofNat (twos v).length).toNat = (twos v).length :=
    uint8_toNat_ofNat_lt (by omega)
  simp only [encode, List.cons_append, parse, htoNat]
  split
  · rw [takeExact_append]
    dsimp only
    split
    · rw [decodeTwos_twos]
    · exact absurd (isMinimal_twos v) ‹¬ (isMinimal (twos v) = true)›
  · exact absurd ⟨hpos, hle⟩ ‹¬ (1 ≤ (twos v).length ∧ (twos v).length ≤ 126)›

end Submission.DerInteger
