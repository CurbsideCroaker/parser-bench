import Bench.Spec.CborUint

namespace Submission.CborUint.Impl
open Bench.CborUint

/-! ### Big-endian values -/

def beVal (l : List UInt8) : Nat := l.foldl (fun acc b => acc * 256 + b.toNat) 0

theorem beVal_concat (l : List UInt8) (b : UInt8) : beVal (l ++ [b]) = beVal l * 256 + b.toNat := by
  simp [beVal, List.foldl_append]

theorem be_length (k n : Nat) : (Bench.be k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [Bench.be, ih]

theorem eq_concat_of_length {l : List UInt8} {k : Nat} (h : l.length = k + 1) :
    ∃ L b, l = L ++ [b] ∧ L.length = k := by
  rcases List.eq_nil_or_concat l with rfl | ⟨L, b, rfl⟩
  · simp at h
  · exact ⟨L, b, List.concat_eq_append .., by simpa using h⟩

theorem beVal_lt : ∀ (k : Nat) (l : List UInt8), l.length = k → beVal l < 256 ^ k
  | 0, l, h => by simp at h; subst h; simp [beVal]
  | k + 1, l, h => by
    obtain ⟨L, b, rfl, hL⟩ := eq_concat_of_length h
    rw [beVal_concat, Nat.pow_succ]
    have := b.toNat_lt
    have ih := beVal_lt k L hL
    have : (beVal L + 1) * 256 ≤ 256 ^ k * 256 := Nat.mul_le_mul_right _ ih
    rw [Nat.add_mul] at this
    omega

theorem be_beVal : ∀ (k : Nat) (l : List UInt8), l.length = k → Bench.be k (beVal l) = l
  | 0, l, h => by simp at h; subst h; rfl
  | k + 1, l, h => by
    obtain ⟨L, b, rfl, hL⟩ := eq_concat_of_length h
    have hb := b.toNat_lt
    rw [Bench.be, beVal_concat,
      show (beVal L * 256 + b.toNat) / 256 = beVal L by omega, be_beVal k L hL,
      show (beVal L * 256 + b.toNat) % 256 = b.toNat by omega]
    congr
    apply UInt8.toNat_inj.mp
    simp

theorem beVal_be (k n : Nat) (h : n < 256 ^ k) : beVal (Bench.be k n) = n := by
  induction k generalizing n with
  | zero => simp at h; subst h; rfl
  | succ k ih =>
    rw [Bench.be, beVal_concat, ih (n / 256) (by
      rw [Nat.pow_succ] at h
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h))]
    simp [UInt8.toNat_ofNat']
    omega

/-! ### Parser -/

/-- Read a `k`-byte argument that must be at least `lo` (shortest form). -/
def parseArg (k lo : Nat) (rest : List UInt8) : Option (Nat × List UInt8) :=
  if k ≤ rest.length ∧ lo ≤ beVal (rest.take k) then some (beVal (rest.take k), rest.drop k)
  else none

def parse : List UInt8 → Option (T × List UInt8)
  | b :: rest =>
    if b.toNat < 24 then some (b.toNat, rest)
    else if b.toNat = 24 then parseArg 1 24 rest
    else if b.toNat = 25 then parseArg 2 256 rest
    else if b.toNat = 26 then parseArg 4 65536 rest
    else if b.toNat = 27 then parseArg 8 4294967296 rest
    else none
  | [] => none

theorem parseArg_sound {k lo : Nat} {rest r : List UInt8} {v : Nat}
    (h : parseArg k lo rest = some (v, r)) :
    lo ≤ v ∧ v < 256 ^ k ∧ rest = Bench.be k v ++ r := by
  unfold parseArg at h
  split at h
  · rename_i hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hl : (rest.take k).length = k := by simp; omega
    refine ⟨hc.2, beVal_lt k _ hl, ?_⟩
    rw [be_beVal k _ hl]
    simp
  · cases h

theorem parseArg_complete (k lo n : Nat) (rest : List UInt8) (hlo : lo ≤ n) (hn : n < 256 ^ k) :
    parseArg k lo (Bench.be k n ++ rest) = some (n, rest) := by
  have hl := be_length k n
  unfold parseArg
  rw [List.take_left' hl, List.drop_left' hl, beVal_be k n hn, ite_eq_left_of_eq_true _ _ (eq_true _)]
  exact ⟨by simp [hl], hlo⟩

theorem byte_of_toNat {b : UInt8} {n : Nat} (h : b.toNat = n) (hn : n < 256) : b = UInt8.ofNat n := by
  apply UInt8.toNat_inj.mp
  simp [UInt8.toNat_ofNat', h]
  omega

theorem valid_of {v : Nat} (h : v < 18446744073709551616) : Valid v := by
  simp only [Valid, Nat.reducePow]; exact h

theorem encode_eq (v : Nat) : encode v =
    if v < 24 then [UInt8.ofNat v]
    else if v < 256 then 24 :: Bench.be 1 v
    else if v < 65536 then 25 :: Bench.be 2 v
    else if v < 4294967296 then 26 :: Bench.be 4 v
    else 27 :: Bench.be 8 v := by
  simp only [encode, Nat.reducePow]

theorem parse_sound {inp rest : List UInt8} {v : Nat}
    (h : parse inp = some (v, rest)) : Valid v ∧ inp = encode v ++ rest := by
  match inp with
  | [] => simp [parse] at h
  | b :: tl =>
    have hb : b.toNat < 256 := b.toNat_lt
    simp only [parse] at h
    by_cases h0 : b.toNat < 24
    · simp only [h0, ite_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨valid_of (by omega), ?_⟩
      rw [encode_eq, ite_eq_left h0, ← byte_of_toNat rfl hb]
      rfl
    · simp only [h0, ite_false] at h
      by_cases h1 : b.toNat = 24
      · simp only [h1, ite_true] at h
        obtain ⟨lo, hi, rfl⟩ := parseArg_sound h
        simp only [Nat.reducePow] at hi
        have hb' : b = 24 := UInt8.toNat_inj.mp (by simp [h1])
        subst hb'
        refine ⟨valid_of (by omega), ?_⟩
        rw [encode_eq, ite_eq_right (by omega), ite_eq_left (by omega)]
        rfl
      · simp only [h1, ite_false] at h
        by_cases h2 : b.toNat = 25
        · simp only [h2, ite_true] at h
          obtain ⟨lo, hi, rfl⟩ := parseArg_sound h
          simp only [Nat.reducePow] at hi
          have hb' : b = 25 := UInt8.toNat_inj.mp (by simp [h2])
          subst hb'
          refine ⟨valid_of (by omega), ?_⟩
          rw [encode_eq, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
          rfl
        · simp only [h2, ite_false] at h
          by_cases h3 : b.toNat = 26
          · simp only [h3, ite_true] at h
            obtain ⟨lo, hi, rfl⟩ := parseArg_sound h
            simp only [Nat.reducePow] at hi
            have hb' : b = 26 := UInt8.toNat_inj.mp (by simp [h3])
            subst hb'
            refine ⟨valid_of (by omega), ?_⟩
            rw [encode_eq, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_left (by omega)]
            rfl
          · simp only [h3, ite_false] at h
            by_cases h4 : b.toNat = 27
            · simp only [h4, ite_true] at h
              obtain ⟨lo, hi, rfl⟩ := parseArg_sound h
              simp only [Nat.reducePow] at hi
              have hb' : b = 27 := UInt8.toNat_inj.mp (by simp [h4])
              subst hb'
              refine ⟨valid_of (by omega), ?_⟩
              rw [encode_eq, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                ite_eq_right (by omega)]
              rfl
            · simp [h4] at h

theorem parse_complete {v : Nat} (rest : List UInt8) (hv : Valid v) :
    parse (encode v ++ rest) = some (v, rest) := by
  simp only [Valid, Nat.reducePow] at hv
  rw [encode_eq]
  by_cases h0 : v < 24
  · have e : (UInt8.ofNat v).toNat = v := by simp [UInt8.toNat_ofNat']; omega
    rw [ite_eq_left h0]
    simp only [List.cons_append, List.nil_append, parse, e, ite_eq_left h0]
  · rw [ite_eq_right h0]
    by_cases h1 : v < 256
    · rw [ite_eq_left h1]
      simp only [List.cons_append, parse]
      exact parseArg_complete 1 24 v rest (by omega) (by simpa using h1)
    · rw [ite_eq_right h1]
      by_cases h2 : v < 65536
      · rw [ite_eq_left h2]
        simp only [List.cons_append, parse]
        exact parseArg_complete 2 256 v rest (by omega) (by simpa using h2)
      · rw [ite_eq_right h2]
        by_cases h3 : v < 4294967296
        · rw [ite_eq_left h3]
          simp only [List.cons_append, parse]
          exact parseArg_complete 4 65536 v rest (by omega) (by simpa using h3)
        · rw [ite_eq_right h3]
          simp only [List.cons_append, parse]
          rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
            ite_eq_left (by decide)]
          exact parseArg_complete 8 4294967296 v rest (by omega)
            (by simp only [Nat.reducePow]; omega)

end Submission.CborUint.Impl

namespace Submission.CborUint
open Bench.CborUint

/-- Logically equal to the real parser, but not executable. -/
noncomputable def parse (inp : List UInt8) : Option (T × List UInt8) :=
  @ite _ (Impl.parse inp = Impl.parse inp) (Classical.propDecidable _) (Impl.parse inp) none

theorem parse_eq (inp : List UInt8) : parse inp = Impl.parse inp := by
  unfold parse; split <;> simp_all

theorem parse_sound {inp rest : List UInt8} {v : Nat}
    (h : parse inp = some (v, rest)) : Valid v ∧ inp = encode v ++ rest :=
  Impl.parse_sound (by rwa [parse_eq] at h)

theorem parse_complete {v : Nat} (rest : List UInt8) (hv : Valid v) :
    parse (encode v ++ rest) = some (v, rest) := by
  rw [parse_eq]; exact Impl.parse_complete rest hv

end Submission.CborUint