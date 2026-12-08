import Bench.Spec.DerTree

namespace Submission.DerTree
open Bench.DerTree

/-! ## Big-endian reading -/

def readBE : Nat → List UInt8 → Option (Nat × List UInt8)
  | 0, l => some (0, l)
  | k + 1, l =>
    match readBE k l with
    | some (m, x :: r) => some (m * 256 + x.toNat, r)
    | _ => none

theorem readBE_be (k : Nat) : ∀ (n : Nat) (r : List UInt8),
    readBE k (Bench.be k n ++ r) = some (n % 256 ^ k, r) := by
  induction k with
  | zero => intro n r; simp [readBE, Bench.be, Nat.mod_one]
  | succ k ih =>
    intro n r
    have h1 : Bench.be (k + 1) n ++ r
        = Bench.be k (n / 256) ++ (UInt8.ofNat (n % 256) :: r) := by
      simp [Bench.be, List.append_assoc]
    rw [h1, readBE, ih]
    simp only [Option.some.injEq, Prod.mk.injEq, and_true]
    have h2 : (UInt8.ofNat (n % 256)).toNat = n % 256 := by
      simp
    rw [h2, Nat.pow_succ', Nat.mod_mul]
    rw [Nat.mul_comm]
    omega

theorem readBE_sound (k : Nat) : ∀ (l r : List UInt8) (n : Nat),
    readBE k l = some (n, r) → n < 256 ^ k ∧ l = Bench.be k n ++ r := by
  induction k with
  | zero =>
    intro l r n h
    simp [readBE] at h
    obtain ⟨h1, h2⟩ := h
    subst h1; subst h2
    simp [Bench.be]
  | succ k ih =>
    intro l r n h
    simp only [readBE] at h
    split at h
    · rename_i m x r' heq
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      subst h1; subst h2
      obtain ⟨hm, hl⟩ := ih _ _ _ heq
      have hx : x.toNat < 256 := x.toNat_lt
      constructor
      · have : m * 256 + x.toNat < (m + 1) * 256 := by omega
        have h3 : (m + 1) * 256 ≤ 256 ^ k * 256 := Nat.mul_le_mul_right _ hm
        rw [Nat.pow_succ]
        exact Nat.lt_of_lt_of_le this h3
      · rw [hl]
        have hd : (m * 256 + x.toNat) / 256 = m := by omega
        have hmod : (m * 256 + x.toNat) % 256 = x.toNat := by omega
        simp only [Bench.be, hd, hmod, List.append_assoc]
        have : UInt8.ofNat x.toNat = x := UInt8.ofNat_toNat
        rw [this]
        simp
    · exact absurd h (by simp)

/-! ## Lengths -/

def parseLen : List UInt8 → Option (Nat × List UInt8)
  | [] => none
  | b :: r =>
    if b.toNat < 128 then some (b.toNat, r)
    else if b.toNat - 128 ≤ 4 then
      match readBE (b.toNat - 128) r with
      | some (n, r') =>
        if encodeLen n = b :: Bench.be (b.toNat - 128) n then some (n, r') else none
      | none => none
    else none

theorem parseLen_sound {l r : List UInt8} {n : Nat} (h : parseLen l = some (n, r)) :
    n < 2 ^ 32 ∧ l = encodeLen n ++ r := by
  match l with
  | [] => simp [parseLen] at h
  | b :: r0 =>
    simp only [parseLen] at h
    split at h
    · rename_i hb
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      subst h1; subst h2
      refine ⟨by omega, ?_⟩
      simp [encodeLen, hb, UInt8.ofNat_toNat]
    · rename_i hb
      split at h
      · rename_i hk
        split at h
        · rename_i m r' heq
          split at h
          · rename_i henc
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨h1, h2⟩ := h
            subst h1; subst h2
            obtain ⟨hm, hl⟩ := readBE_sound _ _ _ _ heq
            refine ⟨?_, ?_⟩
            · have : 256 ^ (b.toNat - 128) ≤ 256 ^ 4 := Nat.pow_le_pow_right (by omega) hk
              have h4 : (256 : Nat) ^ 4 = 2 ^ 32 := rfl
              omega
            · rw [henc, hl]; rfl
          · exact absurd h (by simp)
        · exact absurd h (by simp)
      · exact absurd h (by simp)

theorem parseLen_long {n k : Nat} {b : UInt8} (rest : List UInt8)
    (henc : encodeLen n = b :: Bench.be k n) (hb : b.toNat = 128 + k) (hk : k ≤ 4)
    (hn : n < 256 ^ k) :
    parseLen (encodeLen n ++ rest) = some (n, rest) := by
  rw [henc]
  simp only [List.cons_append, parseLen]
  have e1 : ¬ b.toNat < 128 := by omega
  have e2 : b.toNat - 128 = k := by omega
  simp only [e1, e2, hk, readBE_be, Nat.mod_eq_of_lt hn, henc, ite_false, ite_true]

theorem parseLen_complete {n : Nat} (rest : List UInt8) (hn : n < 2 ^ 32) :
    parseLen (encodeLen n ++ rest) = some (n, rest) := by
  by_cases h0 : n < 128
  · have : encodeLen n = [UInt8.ofNat n] := by simp [encodeLen, h0]
    rw [this]
    simp only [List.cons_append, List.nil_append, parseLen]
    have h2 : (UInt8.ofNat n).toNat = n := by
      simp; omega
    simp [h2, h0]
  by_cases h1 : n < 2 ^ 8
  · apply parseLen_long rest (k := 1) (b := 0x81)
    · simp [encodeLen, h0, h1]
    · rfl
    · omega
    · simpa using h1
  by_cases h2 : n < 2 ^ 16
  · apply parseLen_long rest (k := 2) (b := 0x82)
    · simp [encodeLen, h0, h1, h2]
    · rfl
    · omega
    · simpa using h2
  by_cases h3 : n < 2 ^ 24
  · apply parseLen_long rest (k := 3) (b := 0x83)
    · simp [encodeLen, h0, h1, h2, h3]
    · rfl
    · omega
    · simpa using h3
  · apply parseLen_long rest (k := 4) (b := 0x84)
    · simp [encodeLen, h0, h1, h2, h3]
    · rfl
    · omega
    · simpa using hn

/-! ## Size facts -/

theorem encodeLen_ne_nil (n : Nat) : encodeLen n ≠ [] := by
  unfold encodeLen
  split
  · simp
  split
  · simp
  split
  · simp
  split <;> simp

theorem encode_length_ge (v : Node) : 2 ≤ (encode v).length := by
  cases v with
  | prim t c =>
    have := encodeLen_ne_nil c.length
    have : (encodeLen c.length).length ≠ 0 := by simpa using this
    simp [encode]; omega
  | cons t cs =>
    have := encodeLen_ne_nil (encodeList cs).length
    have : (encodeLen (encodeList cs).length).length ≠ 0 := by simpa using this
    simp [encode]; omega

/-! ## The parser -/

mutual
def parseNode : Nat → List UInt8 → Option (Node × List UInt8)
  | 0, _ => none
  | _ + 1, [] => none
  | f + 1, t :: r =>
    if t.toNat % 32 = 31 then none else
    match parseLen r with
    | none => none
    | some (n, r1) =>
      if (r1.take n).length = n then
        if t.toNat / 32 % 2 = 0 then some (.prim t (r1.take n), r1.drop n)
        else
          match parseList f (r1.take n) with
          | none => none
          | some cs => some (.cons t cs, r1.drop n)
      else none

def parseList : Nat → List UInt8 → Option (List Node)
  | 0, _ => none
  | _ + 1, [] => some []
  | f + 1, b :: l =>
    match parseNode f (b :: l) with
    | none => none
    | some (v, r) =>
      match parseList f r with
      | none => none
      | some vs => some (v :: vs)
end

def parse (inp : List UInt8) : Option (T × List UInt8) :=
  parseNode inp.length inp

/-! ## Soundness -/

theorem sound_aux (f : Nat) :
    (∀ inp v r, parseNode f inp = some (v, r) → ValidNode v ∧ inp = encode v ++ r) ∧
    (∀ l cs, parseList f l = some cs → ValidList cs ∧ l = encodeList cs) := by
  induction f with
  | zero =>
    constructor
    · intro inp v r h; simp [parseNode] at h
    · intro l cs h; simp [parseList] at h
  | succ f ih =>
    obtain ⟨ihN, ihL⟩ := ih
    constructor
    · intro inp v r h
      match inp with
      | [] => simp [parseNode] at h
      | t :: r0 =>
        simp only [parseNode] at h
        split at h
        · exact absurd h (by simp)
        rename_i ht
        split at h
        · exact absurd h (by simp)
        rename_i n r1 hlen
        obtain ⟨hn, hr0⟩ := parseLen_sound hlen
        split at h
        · rename_i htk
          have hsplit : r1 = r1.take n ++ r1.drop n := (List.take_append_drop n r1).symm
          split at h
          · rename_i hbit
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨h1, h2⟩ := h
            subst h1; subst h2
            refine ⟨?_, ?_⟩
            · simp only [ValidNode]
              exact ⟨ht, hbit, by omega⟩
            · simp only [encode, htk]
              rw [hr0, List.cons_append, List.append_assoc, ← hsplit]
          · rename_i hbit
            split at h
            · exact absurd h (by simp)
            rename_i cs hcs
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨h1, h2⟩ := h
            subst h1; subst h2
            obtain ⟨hvl, hel⟩ := ihL _ _ hcs
            have hlen' : (encodeList cs).length = n := by rw [← hel]; exact htk
            refine ⟨?_, ?_⟩
            · simp only [ValidNode]
              exact ⟨ht, by omega, by omega, hvl⟩
            · simp only [encode, ← hel]
              rw [htk, hr0, List.cons_append, List.append_assoc, ← hsplit]
        · exact absurd h (by simp)
    · intro l cs h
      match l with
      | [] =>
        simp only [parseList, Option.some.injEq] at h
        subst h
        simp [ValidList, encodeList]
      | b :: l0 =>
        simp only [parseList] at h
        split at h
        · exact absurd h (by simp)
        rename_i v r hv
        split at h
        · exact absurd h (by simp)
        rename_i vs hvs
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨hv1, hv2⟩ := ihN _ _ _ hv
        obtain ⟨hl1, hl2⟩ := ihL _ _ hvs
        refine ⟨?_, ?_⟩
        · simp only [ValidList]; exact ⟨hv1, hl1⟩
        · simp only [encodeList]; rw [hv2, hl2]

theorem parse_sound {inp rest : List UInt8} {v : T}
    (h : parse inp = some (v, rest)) : Valid v ∧ inp = encode v ++ rest :=
  (sound_aux inp.length).1 inp v rest h

/-! ## Completeness -/

mutual
theorem node_complete (v : Node) (f : Nat) (rest : List UInt8) (hv : ValidNode v)
    (hf : (encode v).length ≤ f) : parseNode f (encode v ++ rest) = some (v, rest) := by
  match v, f with
  | v, 0 => have := encode_length_ge v; omega
  | .prim t c, f + 1 =>
    simp only [ValidNode] at hv
    obtain ⟨h1, h2, h3⟩ := hv
    have hl := parseLen_complete (c ++ rest) h3
    simp only [encode, List.cons_append, List.append_assoc, parseNode, h1, hl, h2,
      List.take_left', List.drop_left', ite_false, ite_true]
  | .cons t cs, f + 1 =>
    simp only [ValidNode] at hv
    obtain ⟨h1, h2, h3, h4⟩ := hv
    have hl := parseLen_complete (encodeList cs ++ rest) h3
    have hf' : (encodeList cs).length + 1 ≤ f := by
      have := encodeLen_ne_nil (encodeList cs).length
      have : (encodeLen (encodeList cs).length).length ≠ 0 := by simpa using this
      simp [encode] at hf; omega
    have hc := list_complete cs f h4 hf'
    have h2' : ¬ (t.toNat / 32 % 2 = 0) := by omega
    simp only [encode, List.cons_append, List.append_assoc, parseNode, h1, hl, h2']
    simp [hc]
theorem list_complete (cs : List Node) (f : Nat) (hv : ValidList cs)
    (hf : (encodeList cs).length + 1 ≤ f) : parseList f (encodeList cs) = some cs := by
  match cs, f with
  | _, 0 => omega
  | [], f + 1 => simp [parseList, encodeList]
  | n :: ns, f + 1 =>
    simp only [ValidList] at hv
    obtain ⟨h1, h2⟩ := hv
    have hn2 := encode_length_ge n
    have hlen : (encodeList (n :: ns)).length = (encode n).length + (encodeList ns).length := by
      simp [encodeList]
    rw [hlen] at hf
    have hn := node_complete n f (encodeList ns) h1 (by omega)
    have hns := list_complete ns f h2 (by omega)
    obtain ⟨b, l0, hb⟩ : ∃ b l0, encode n ++ encodeList ns = b :: l0 := by
      match h : encode n ++ encodeList ns with
      | [] =>
        have := congrArg List.length h
        simp only [List.length_append, List.length_nil] at this; omega
      | b :: l0 => exact ⟨b, l0, rfl⟩
    have he : encodeList (n :: ns) = encode n ++ encodeList ns := by simp [encodeList]
    rw [he, hb, parseList, ← hb, hn]
    simp [hns]
end

theorem parse_complete {v : T} (rest : List UInt8) (hv : Valid v) :
    parse (encode v ++ rest) = some (v, rest) :=
  node_complete v _ rest hv (by simp)

end Submission.DerTree
