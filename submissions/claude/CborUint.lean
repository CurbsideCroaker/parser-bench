import Bench.Spec.CborUint

namespace Submission.CborUint
open Bench.CborUint

/-- One step of big-endian accumulation. -/
def step (acc : Nat) (b : UInt8) : Nat := acc * 256 + b.toNat

/-- Read exactly `k` bytes as a big-endian number, starting from accumulator `acc`. -/
def readAcc : Nat → Nat → List UInt8 → Option (Nat × List UInt8)
  | 0, acc, l => some (acc, l)
  | _ + 1, _, [] => none
  | k + 1, acc, b :: l => readAcc k (step acc b) l

def parse : List UInt8 → Option (T × List UInt8)
  | [] => none
  | b :: l =>
    if b.toNat < 24 then some (b.toNat, l)
    else if b = 0x18 then
      match readAcc 1 0 l with
      | some (v, r) => if 24 ≤ v then some (v, r) else none
      | none => none
    else if b = 0x19 then
      match readAcc 2 0 l with
      | some (v, r) => if 2 ^ 8 ≤ v then some (v, r) else none
      | none => none
    else if b = 0x1a then
      match readAcc 4 0 l with
      | some (v, r) => if 2 ^ 16 ≤ v then some (v, r) else none
      | none => none
    else if b = 0x1b then
      match readAcc 8 0 l with
      | some (v, r) => if 2 ^ 32 ≤ v then some (v, r) else none
      | none => none
    else none

theorem readAcc_append (l rest : List UInt8) :
    ∀ (acc : Nat), readAcc l.length acc (l ++ rest) = some (l.foldl step acc, rest) := by
  induction l with
  | nil => intro acc; simp [readAcc]
  | cons b l ih =>
    intro acc
    simp only [List.length_cons, List.cons_append, readAcc, List.foldl_cons]
    exact ih _

theorem readAcc_sound : ∀ (k acc : Nat) (inp : List UInt8) (v : Nat) (rest : List UInt8),
    readAcc k acc inp = some (v, rest) →
      ∃ l : List UInt8, l.length = k ∧ inp = l ++ rest ∧ v = l.foldl step acc := by
  intro k
  induction k with
  | zero =>
    intro acc inp v rest h
    simp [readAcc] at h
    exact ⟨[], rfl, by simp [h.2], by simp [h.1]⟩
  | succ k ih =>
    intro acc inp v rest h
    cases inp with
    | nil => simp [readAcc] at h
    | cons b inp =>
      simp only [readAcc] at h
      obtain ⟨l, hl, hi, hv⟩ := ih _ _ _ _ h
      exact ⟨b :: l, by simp [hl], by simp [hi], by simp [hv]⟩

theorem be_length : ∀ (k n : Nat), (Bench.be k n).length = k := by
  intro k
  induction k with
  | zero => intro n; rfl
  | succ k ih => intro n; simp [Bench.be, ih]

theorem foldl_be : ∀ (k n : Nat), (Bench.be k n).foldl step 0 = n % 256 ^ k := by
  intro k
  induction k with
  | zero => intro n; simp [Bench.be, Nat.mod_one]
  | succ k ih =>
    intro n
    simp only [Bench.be, List.foldl_append, ih, List.foldl_cons, List.foldl_nil, step]
    have h1 : (UInt8.ofNat (n % 256)).toNat = n % 256 := by
      simp [UInt8.toNat_ofNat']
    rw [h1, Nat.pow_succ, Nat.mul_comm (256 ^ k) 256, Nat.mod_mul]
    rw [Nat.mul_comm]
    omega

theorem be_foldl_rev (r : List UInt8) :
    Bench.be r.reverse.length (r.reverse.foldl step 0) = r.reverse ∧
      r.reverse.foldl step 0 < 256 ^ r.reverse.length := by
  induction r with
  | nil => simp [Bench.be]
  | cons b r ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hb : b.toNat < 256 := b.toNat_lt
    simp only [List.reverse_cons, List.length_append, List.length_cons, List.length_nil,
      List.foldl_append, List.foldl_cons, List.foldl_nil, step]
    constructor
    · simp only [Bench.be]
      have hd : (r.reverse.foldl step 0 * 256 + b.toNat) / 256 = r.reverse.foldl step 0 := by
        omega
      have hm : (r.reverse.foldl step 0 * 256 + b.toNat) % 256 = b.toNat := by omega
      rw [hd, hm, ih1]
      simp
    · have : (r.reverse.foldl step 0 + 1) * 256 ≤ 256 ^ r.reverse.length * 256 :=
        Nat.mul_le_mul_right _ ih2
      rw [Nat.pow_succ]
      rw [Nat.add_mul] at this
      omega

theorem be_foldl (l : List UInt8) :
    Bench.be l.length (l.foldl step 0) = l ∧ l.foldl step 0 < 256 ^ l.length := by
  have := be_foldl_rev l.reverse
  rw [List.reverse_reverse] at this
  exact this

theorem valid_of (n : Nat) (h : n < 2 ^ 64) : Valid n := h

theorem readAcc_be (k n : Nat) (rest : List UInt8) :
    readAcc k 0 (Bench.be k n ++ rest) = some (n % 256 ^ k, rest) := by
  have := readAcc_append (Bench.be k n) rest 0
  rw [be_length, foldl_be] at this
  exact this

theorem readAcc_sound' {k : Nat} {inp : List UInt8} {v : Nat} {rest : List UInt8}
    (h : readAcc k 0 inp = some (v, rest)) :
    v < 256 ^ k ∧ inp = Bench.be k v ++ rest := by
  obtain ⟨l, hl, hi, hv⟩ := readAcc_sound k 0 inp v rest h
  obtain ⟨h1, h2⟩ := be_foldl l
  subst hl hv
  exact ⟨h2, by rw [h1]; exact hi⟩

theorem parse_sound {inp rest : List UInt8} {v : T}
    (h : parse inp = some (v, rest)) : Valid v ∧ inp = encode v ++ rest := by
  cases inp with
  | nil => simp [parse] at h
  | cons b l =>
    simp only [parse] at h
    by_cases h0 : b.toNat < 24
    · simp only [h0, ↓reduceIte] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨?_, ?_⟩
      · exact valid_of _ (by omega)
      · simp [encode, h0]
    · simp only [h0, ↓reduceIte] at h
      by_cases h1 : b = 0x18
      · simp only [h1, ↓reduceIte] at h
        split at h
        · rename_i v' r' hr
          split at h
          · rename_i hge
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨hlt, hl⟩ := readAcc_sound' hr
            refine ⟨?_, ?_⟩
            · exact valid_of _ (by omega)
            · have e1 : ¬ v' < 24 := by omega
              have e2 : v' < 2 ^ 8 := by omega
              simp [encode, e1, e2, h1, hl]
          · simp at h
        · simp at h
      simp only [h1, ↓reduceIte] at h
      by_cases h2 : b = 0x19
      · simp only [h2, ↓reduceIte] at h
        split at h
        · rename_i v' r' hr
          split at h
          · rename_i hge
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨hlt, hl⟩ := readAcc_sound' hr
            refine ⟨?_, ?_⟩
            · exact valid_of _ (by omega)
            · have e1 : ¬ v' < 24 := by omega
              have e2 : ¬ v' < 2 ^ 8 := by omega
              have e3 : v' < 2 ^ 16 := by omega
              simp [encode, e1, e2, e3, h2, hl]
          · simp at h
        · simp at h
      simp only [h2, ↓reduceIte] at h
      by_cases h3 : b = 0x1a
      · simp only [h3, ↓reduceIte] at h
        split at h
        · rename_i v' r' hr
          split at h
          · rename_i hge
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨hlt, hl⟩ := readAcc_sound' hr
            refine ⟨?_, ?_⟩
            · exact valid_of _ (by omega)
            · have e1 : ¬ v' < 24 := by omega
              have e2 : ¬ v' < 2 ^ 8 := by omega
              have e3 : ¬ v' < 2 ^ 16 := by omega
              have e4 : v' < 2 ^ 32 := by omega
              simp [encode, e1, e2, e3, e4, h3, hl]
          · simp at h
        · simp at h
      simp only [h3, ↓reduceIte] at h
      by_cases h4 : b = 0x1b
      · simp only [h4, ↓reduceIte] at h
        split at h
        · rename_i v' r' hr
          split at h
          · rename_i hge
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨hlt, hl⟩ := readAcc_sound' hr
            refine ⟨?_, ?_⟩
            · exact valid_of _ (by omega)
            · have e1 : ¬ v' < 24 := by omega
              have e2 : ¬ v' < 2 ^ 8 := by omega
              have e3 : ¬ v' < 2 ^ 16 := by omega
              have e4 : ¬ v' < 2 ^ 32 := by omega
              simp [encode, e1, e2, e3, e4, h4, hl]
          · simp at h
        · simp at h
      simp only [h4, ↓reduceIte] at h
      simp at h

theorem parse_complete_nat (v : Nat) (rest : List UInt8) (hv : v < 2 ^ 64) :
    parse (encode v ++ rest) = some (v, rest) := by
  unfold encode
  by_cases e1 : v < 24
  · simp only [e1, ↓reduceIte]
    have : (UInt8.ofNat v).toNat = v := by
      simp only [UInt8.toNat_ofNat']; omega
    simp [parse, this, e1]
  simp only [e1, ↓reduceIte]
  by_cases e2 : v < 2 ^ 8
  · simp only [e2, ↓reduceIte]
    have hr := readAcc_be 1 v rest
    have hm : v % 256 ^ 1 = v := Nat.mod_eq_of_lt (by omega)
    rw [hm] at hr
    have hge : 24 ≤ v := by omega
    simp [parse, hr, hge]
  simp only [e2, ↓reduceIte]
  by_cases e3 : v < 2 ^ 16
  · simp only [e3, ↓reduceIte]
    have hr := readAcc_be 2 v rest
    have hm : v % 256 ^ 2 = v := Nat.mod_eq_of_lt (by omega)
    rw [hm] at hr
    have hge : 2 ^ 8 ≤ v := by omega
    simp [parse, hr, hge]
  simp only [e3, ↓reduceIte]
  by_cases e4 : v < 2 ^ 32
  · simp only [e4, ↓reduceIte]
    have hr := readAcc_be 4 v rest
    have hm : v % 256 ^ 4 = v := Nat.mod_eq_of_lt (by omega)
    rw [hm] at hr
    have hge : 2 ^ 16 ≤ v := by omega
    simp [parse, hr, hge]
  simp only [e4, ↓reduceIte]
  have hr := readAcc_be 8 v rest
  have hm : v % 256 ^ 8 = v := Nat.mod_eq_of_lt (by omega)
  rw [hm] at hr
  have hge : 2 ^ 32 ≤ v := by omega
  simp [parse, hr, hge]

theorem parse_complete {v : T} (rest : List UInt8) (hv : Valid v) :
    parse (encode v ++ rest) = some (v, rest) :=
  parse_complete_nat v rest hv

end Submission.CborUint
