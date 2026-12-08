import Bench.Spec.DerInteger

namespace Submission.DerInteger
open Bench.DerInteger

/-! ### Signed big-endian values -/

def signedByte (b : UInt8) : Int := if b.toNat < 128 then (b.toNat : Int) else (b.toNat : Int) - 256

def sval : List UInt8 → Int
  | [] => 0
  | b :: bs => bs.foldl (fun acc x => acc * 256 + (x.toNat : Int)) (signedByte b)

/-- Half the range of a `k`-byte two's complement value: 2^(8k-1). -/
def BN (k : Nat) : Nat := 128 * 256 ^ (k - 1)

def InR (k : Nat) (v : Int) : Prop := -(BN k : Int) ≤ v ∧ v < (BN k : Int)

theorem BN_succ (j : Nat) : BN (j + 2) = BN (j + 1) * 256 := by
  simp [BN, Nat.pow_succ, Nat.mul_assoc]

theorem BN_one : BN 1 = 128 := rfl

theorem BN_mono {j k : Nat} (h : j ≤ k) : BN j ≤ BN k := by
  unfold BN
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

theorem sval_concat {l : List UInt8} (hl : l ≠ []) (x : UInt8) :
    sval (l ++ [x]) = sval l * 256 + (x.toNat : Int) := by
  match l, hl with
  | b :: bs, _ => simp [sval, List.foldl_append]

theorem eq_concat_of_length {l : List UInt8} {k : Nat} (h : l.length = k + 1) :
    ∃ L x, l = L ++ [x] ∧ L.length = k := by
  rcases List.eq_nil_or_concat l with rfl | ⟨L, x, rfl⟩
  · simp at h
  · exact ⟨L, x, List.concat_eq_append .., by simpa using h⟩

theorem sval_range : ∀ (j : Nat) (l : List UInt8), l.length = j + 1 → InR (j + 1) (sval l)
  | 0, l, h => by
    match l, h with
    | [b], _ =>
      have := b.toNat_lt
      show InR 1 _
      simp only [sval, List.foldl_nil, signedByte, InR, BN_one]
      split <;> omega
  | j + 1, l, h => by
    obtain ⟨L, x, rfl, hL⟩ := eq_concat_of_length h
    have hne : L ≠ [] := by intro h'; subst h'; simp at hL
    have ih := sval_range j L hL
    have hx := x.toNat_lt
    have hc : ((BN (j + 1 + 1) : Nat) : Int) = (BN (j + 1) : Int) * 256 := by
      rw [BN_succ]; omega
    unfold InR at ih ⊢
    rw [sval_concat hne]
    omega

theorem byte_eq {b c : UInt8} (h : b.toNat = c.toNat) : b = c := UInt8.toNat_inj.mp h

theorem sval_inj : ∀ (j : Nat) (l l' : List UInt8), l.length = j + 1 → l'.length = j + 1 →
    sval l = sval l' → l = l'
  | 0, l, l', h, h', hv => by
    match l, l', h, h' with
    | [b], [c], _, _ =>
      have := b.toNat_lt
      have := c.toNat_lt
      simp only [sval, List.foldl_nil, signedByte] at hv
      have : b.toNat = c.toNat := by split at hv <;> split at hv <;> omega
      rw [byte_eq this]
  | j + 1, l, l', h, h', hv => by
    obtain ⟨L, x, rfl, hL⟩ := eq_concat_of_length h
    obtain ⟨L', y, rfl, hL'⟩ := eq_concat_of_length h'
    have hne : L ≠ [] := by intro e; subst e; simp at hL
    have hne' : L' ≠ [] := by intro e; subst e; simp at hL'
    rw [sval_concat hne, sval_concat hne'] at hv
    have hx := x.toNat_lt
    have hy := y.toNat_lt
    have hxy : x.toNat = y.toNat := by omega
    have hLL : sval L = sval L' := by omega
    rw [sval_inj j L L' hL hL' hLL, byte_eq hxy]

/-! ### Facts about the specification's `twos` -/

theorem twos_small {i : Int} (h : -128 ≤ i ∧ i < 128) :
    twos i = [UInt8.ofNat (i % 256).toNat] := by
  rw [twos]; simp [h]

theorem twos_big {i : Int} (h : ¬ (-128 ≤ i ∧ i < 128)) :
    twos i = twos (i / 256) ++ [UInt8.ofNat (i % 256).toNat] := by
  rw [twos]; simp only [h, ite_false]

theorem low_byte (i : Int) : ((UInt8.ofNat (i % 256).toNat).toNat : Int) = i % 256 := by
  have h0 : 0 ≤ i % 256 := Int.emod_nonneg _ (by decide)
  have h1 : i % 256 < 256 := Int.emod_lt_of_pos _ (by decide)
  have : (UInt8.ofNat (i % 256).toNat).toNat = (i % 256).toNat := by
    simp [UInt8.toNat_ofNat']; omega
  rw [this]; omega

theorem twos_ne_nil (i : Int) : twos i ≠ [] := by
  by_cases h : -128 ≤ i ∧ i < 128
  · rw [twos_small h]; simp
  · rw [twos_big h]; simp

theorem sval_twos (i : Int) : sval (twos i) = i := by
  induction i using twos.induct with
  | case1 i h =>
    rw [twos_small h]
    have := low_byte i
    simp only [sval, List.foldl_nil, signedByte]
    split <;> omega
  | case2 i h ih =>
    rw [twos_big h, sval_concat (twos_ne_nil _), ih, low_byte]
    omega

theorem twos_len_le : ∀ (j : Nat) (i : Int), InR (j + 1) i → (twos i).length ≤ j + 1
  | 0, i, hi => by
    unfold InR at hi
    rw [BN_one] at hi
    rw [twos_small (by omega)]
    simp
  | j + 1, i, hi => by
    by_cases h : -128 ≤ i ∧ i < 128
    · rw [twos_small h]; simp
    · rw [twos_big h, List.length_append, List.length_singleton]
      have hc : ((BN (j + 1 + 1) : Nat) : Int) = (BN (j + 1) : Int) * 256 := by
        rw [BN_succ]; omega
      have : InR (j + 1) (i / 256) := by
        unfold InR at hi ⊢
        omega
      have := twos_len_le j (i / 256) this
      omega

theorem twos_len_pos (i : Int) : 1 ≤ (twos i).length := by
  have := twos_ne_nil i
  cases h : twos i with
  | nil => exact absurd h this
  | cons _ _ => simp

theorem InR_mono {j k : Nat} {v : Int} (h : j ≤ k) (hv : InR j v) : InR k v := by
  have := BN_mono h
  unfold InR at hv ⊢
  omega

/-! ### Parser -/

def parse : List UInt8 → Option (T × List UInt8)
  | t :: n :: rest =>
    if t.toNat = 2 ∧ 1 ≤ n.toNat ∧ n.toNat ≤ 126 ∧ n.toNat ≤ rest.length then
      if n.toNat = 1 ∨ ¬ (-(BN (n.toNat - 1) : Int) ≤ sval (rest.take n.toNat) ∧
          sval (rest.take n.toNat) < (BN (n.toNat - 1) : Int)) then
        some (sval (rest.take n.toNat), rest.drop n.toNat)
      else none
    else none
  | _ => none

theorem BN_126 : ((BN 126 : Nat) : Int) = 2 ^ 1007 := by
  have : BN 126 = 2 ^ 1007 := by
    show 128 * 256 ^ 125 = 2 ^ 1007
    rw [show (256 : Nat) = 2 ^ 8 from rfl, show (128 : Nat) = 2 ^ 7 from rfl, ← Nat.pow_mul,
      ← Nat.pow_add]
  rw [this, Int.natCast_pow]
  rfl

theorem byte_of_toNat {b : UInt8} {n : Nat} (h : b.toNat = n) (hn : n < 256) : b = UInt8.ofNat n := by
  apply UInt8.toNat_inj.mp
  simp [UInt8.toNat_ofNat', h]
  omega

theorem parse_sound {inp rest : List UInt8} {v : Int}
    (h : parse inp = some (v, rest)) : Valid v ∧ inp = encode v ++ rest := by
  match inp with
  | t :: n :: tl =>
    simp only [parse] at h
    split at h
    · rename_i hc
      obtain ⟨ht, hk1, hk2, hkl⟩ := hc
      split at h
      · rename_i hmin
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        -- write k for the declared length
        generalize hk : n.toNat = k at *
        have hl : (tl.take k).length = k := by simp; omega
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        have hr := sval_range j _ hl
        have hle := twos_len_le j _ hr
        have hlen : (twos (sval (tl.take (j + 1)))).length = j + 1 := by
          apply Nat.le_antisymm hle
          apply Nat.not_lt.mp
          intro hlt'
          have hlt : (twos (sval (tl.take (j + 1)))).length ≤ j := by omega
          have hpos := twos_len_pos (sval (tl.take (j + 1)))
          obtain ⟨m, hm⟩ : ∃ m, (twos (sval (tl.take (j + 1)))).length = m + 1 :=
            ⟨(twos (sval (tl.take (j + 1)))).length - 1, by omega⟩
          have h1 := sval_range m _ hm
          rw [sval_twos] at h1
          have h2 := InR_mono (show m + 1 ≤ j + 1 - 1 by omega) h1
          rcases hmin with h3 | h3
          · omega
          · exact h3 h2
        have heq : twos (sval (tl.take (j + 1))) = tl.take (j + 1) :=
          sval_inj j _ _ hlen hl (sval_twos _)
        refine ⟨?_, ?_⟩
        · have := InR_mono (show j + 1 ≤ 126 by omega) hr
          unfold InR at this
          rw [BN_126] at this
          exact this
        · simp only [encode, heq, hlen, List.cons_append, List.append_assoc,
            List.take_append_drop, List.cons.injEq, and_true]
          exact ⟨byte_of_toNat ht (by decide), byte_of_toNat (hk.trans hl.symm) (by omega)⟩
      · cases h
    · cases h
  | [] => simp [parse] at h
  | [_] => simp [parse] at h

theorem parse_complete {v : Int} (rest : List UInt8) (hv : Valid v) :
    parse (encode v ++ rest) = some (v, rest) := by
  have hv' : InR 126 v := by unfold InR; rw [BN_126]; exact hv
  have hle := twos_len_le 125 v hv'
  have hpos := twos_len_pos v
  have e : (UInt8.ofNat (twos v).length).toNat = (twos v).length := by
    simp [UInt8.toNat_ofNat']; omega
  have e2 : (2 : UInt8).toNat = 2 := rfl
  simp only [encode, List.cons_append, parse, e, e2, List.take_left', List.drop_left',
    sval_twos, List.length_append]
  rw [ite_eq_left (by simp only [true_and]; omega), ite_eq_left]
  by_cases h1 : (twos v).length = 1
  · exact Or.inl h1
  · refine Or.inr fun h2 => ?_
    obtain ⟨m, hm⟩ : ∃ m, (twos v).length - 1 = m + 1 := ⟨(twos v).length - 2, by omega⟩
    have := twos_len_le m v (hm ▸ h2)
    omega

end Submission.DerInteger
