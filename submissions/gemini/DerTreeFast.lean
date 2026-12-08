import Bench.Spec.DerTreeFast

namespace Submission.DerTreeFast
open Bench.DerTreeFast

/-! ## ByteArray / List bridge lemmas -/

private theorem toList_loop_eq (bs : ByteArray) (i : Nat) (r : List UInt8) :
    ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
  rw [ByteArray.toList.loop.eq_1]
  split
  · rename_i hlt
    have ih := toList_loop_eq bs (i + 1) (bs.get! i :: r)
    rw [ih]
    have hget : bs.get! i = bs.data.toList[i]'(by simp [ByteArray.size_data, hlt]) := by
      simp [ByteArray.get!, hlt]
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, hget,
        ← List.drop_eq_getElem_cons]
  · rename_i hge
    have : bs.data.toList.drop i = [] := by
      apply List.drop_eq_nil_of_le
      simp [ByteArray.size_data]
      omega
    rw [this, List.append_nil]
termination_by bs.size - i

private theorem toList_eq_data_toList (bs : ByteArray) :
    bs.toList = bs.data.toList := by
  rw [ByteArray.toList.eq_def, toList_loop_eq]
  simp

private theorem length_toList (bs : ByteArray) :
    bs.toList.length = bs.size := by
  rw [toList_eq_data_toList, Array.length_toList, ByteArray.size_data]

private theorem toList_injective {a b : ByteArray} (h : a.toList = b.toList) : a = b := by
  rw [toList_eq_data_toList, toList_eq_data_toList] at h
  cases a with | mk da =>
  cases b with | mk db =>
  cases da with | mk la =>
  cases db with | mk lb =>
  simp at h
  subst h
  rfl

private theorem getElem_eq_toList_getElem (bs : ByteArray) (i : Nat) (h : i < bs.size) :
    bs[i] = bs.toList[i]'(by rw [length_toList]; exact h) := by
  have h1 : bs[i] = bs.data[i]'(by rw [ByteArray.size_data]; exact h) := rfl
  rw [h1]
  simp [toList_eq_data_toList]

private theorem drop_eq_cons (bs : ByteArray) (i : Nat) (h : i < bs.size) :
    bs.toList.drop i = bs[i] :: bs.toList.drop (i + 1) := by
  rw [getElem_eq_toList_getElem bs i h]
  exact List.drop_eq_getElem_cons (by rw [length_toList]; exact h)

private theorem toList_extract (bs : ByteArray) (b e : Nat) :
    (bs.extract b e).toList = (bs.toList.drop b).take (e - b) := by
  rw [toList_eq_data_toList, ByteArray.data_extract, Array.toList_extract,
      List.extract_eq_take_drop, ← toList_eq_data_toList]

/-! ## Bitwise UInt8 helper lemmas -/

private theorem uint8_and_1f_ne_iff (b : UInt8) :
    (b &&& 0x1F != 0x1F) = true ↔ b.toNat % 32 ≠ 31 := by
  have hlt := b.toNat_lt
  have hand : (b &&& 0x1F).toNat = b.toNat % 32 := by
    rw [UInt8.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod b.toNat 5
  constructor
  · intro h heq
    simp only [bne_iff_ne, ne_eq] at h
    apply h
    apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    change (b &&& 0x1F).toNat = 31
    omega
  · intro h
    simp only [bne_iff_ne, ne_eq]
    intro heq
    apply h
    have : (b &&& 0x1F).toNat = (0x1F : UInt8).toNat := congrArg UInt8.toNat heq
    change (b &&& 0x1F).toNat = 31 at this
    omega

private theorem and_32_eq (n : Nat) : n &&& 32 = (n / 32 % 2) * 32 := by
  have h5 : n.testBit 5 = decide (n / 32 % 2 = 1) := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  have h32 : (32 : Nat) = 2 ^ 5 := rfl
  rw [h32, Nat.testBit_two_pow]
  by_cases hi : 5 = i
  · subst hi
    simp only [h5]
    rcases Nat.mod_two_eq_zero_or_one (n / 32) with h | h
    · simp [h]
    · simp [h]; decide
  · simp only [hi, decide_false, Bool.and_false]
    rcases Nat.mod_two_eq_zero_or_one (n / 32) with h | h
    · rw [h, Nat.zero_mul, Nat.zero_testBit]
    · rw [h, Nat.one_mul, Nat.testBit_two_pow]
      simp [hi]

private theorem uint8_and_20_eq_zero_iff (b : UInt8) :
    (b &&& 0x20 == 0) = true ↔ b.toNat / 32 % 2 = 0 := by
  have hlt := b.toNat_lt
  have hand : (b &&& 0x20).toNat = (b.toNat / 32 % 2) * 32 := by
    rw [UInt8.toNat_and]
    exact and_32_eq b.toNat
  constructor
  · intro h
    simp only [beq_iff_eq] at h
    have : (b &&& 0x20).toNat = 0 := by rw [h]; rfl
    omega
  · intro h
    simp only [beq_iff_eq]
    apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    change (b &&& 0x20).toNat = 0
    omega

/-! ## Parser implementation -/

@[inline]
private def parseLen (bs : ByteArray) (pos endPos : Nat) (hEnd : endPos ≤ bs.size) :
    Option { p : Nat × Nat // pos < p.2 ∧ p.2 ≤ endPos ∧ p.1 < 2 ^ 32 } :=
  if h0 : pos < endPos then
    let b0 := bs[pos]
    if hlt0 : b0 < 0x80 then
      some ⟨(b0.toNat, pos + 1), by
        have := b0.toNat_lt
        omega⟩
    else if b0 == 0x81 then
      if h1 : pos + 1 < endPos then
        let b1 := bs[pos + 1]
        if b1 ≥ 0x80 then
          some ⟨(b1.toNat, pos + 2), by have := b1.toNat_lt; omega⟩
        else none
      else none
    else if b0 == 0x82 then
      if h2 : pos + 2 < endPos then
        let b1 := bs[pos + 1]
        if b1 != 0 then
          let b2 := bs[pos + 2]
          some ⟨(b1.toNat * 256 + b2.toNat, pos + 3), by
            have := b1.toNat_lt; have := b2.toNat_lt; omega⟩
        else none
      else none
    else if b0 == 0x83 then
      if h3 : pos + 3 < endPos then
        let b1 := bs[pos + 1]
        if b1 != 0 then
          let b2 := bs[pos + 2]
          let b3 := bs[pos + 3]
          some ⟨((b1.toNat * 256 + b2.toNat) * 256 + b3.toNat, pos + 4), by
            have := b1.toNat_lt; have := b2.toNat_lt; have := b3.toNat_lt; omega⟩
        else none
      else none
    else if b0 == 0x84 then
      if h4 : pos + 4 < endPos then
        let b1 := bs[pos + 1]
        if b1 != 0 then
          let b2 := bs[pos + 2]
          let b3 := bs[pos + 3]
          let b4 := bs[pos + 4]
          some ⟨(((b1.toNat * 256 + b2.toNat) * 256 + b3.toNat) * 256 + b4.toNat, pos + 5), by
            have := b1.toNat_lt; have := b2.toNat_lt; have := b3.toNat_lt; have := b4.toNat_lt
            omega⟩
        else none
      else none
    else none
  else none

mutual
private def parseNode (bs : ByteArray) (pos endPos : Nat) (hEnd : endPos ≤ bs.size) :
    Option { p : Node × Nat // pos < p.2 ∧ p.2 ≤ endPos } :=
  if hPos : pos < endPos then
    let tag := bs[pos]
    if tag &&& 0x1F != 0x1F then
      match parseLen bs (pos + 1) endPos hEnd with
      | none => none
      | some ⟨(len, contentStart), hgt, hle, _⟩ =>
        let contentEnd := contentStart + len
        if hFit : contentEnd ≤ endPos then
          if tag &&& 0x20 == 0 then
            some ⟨(.prim tag (bs.extract contentStart contentEnd), contentEnd), by omega⟩
          else
            match parseList bs contentStart contentEnd (by omega) [] with
            | none => none
            | some cs => some ⟨(.cons tag cs, contentEnd), by omega⟩
        else none
    else none
  else none
termination_by 2 * (endPos - pos)

private def parseList (bs : ByteArray) (pos endPos : Nat) (hEnd : endPos ≤ bs.size)
    (acc : List Node) : Option (List Node) :=
  if pos == endPos then
    some acc.reverse
  else if _hlt : pos < endPos then
    match parseNode bs pos endPos hEnd with
    | none => none
    | some ⟨(n, nextPos), _hgt, _hle⟩ =>
      parseList bs nextPos endPos hEnd (n :: acc)
  else
    none
termination_by 2 * (endPos - pos) + 1
end

def parse (bs : ByteArray) : Option (T × Nat) :=
  match parseNode bs 0 bs.size (Nat.le_refl _) with
  | none => none
  | some ⟨p, _⟩ => some p

/-! ## Length parsing proofs -/

private theorem uint8_ofNat_eq {n : Nat} {b : UInt8} (h : n = b.toNat) : UInt8.ofNat n = b := by
  subst h; exact UInt8.ofNat_toNat

private theorem parseLen_sound {bs : ByteArray} {pos endPos : Nat} {hEnd : endPos ≤ bs.size}
    {len pos' : Nat} {hp : pos < pos' ∧ pos' ≤ endPos ∧ len < 2 ^ 32}
    (h : parseLen bs pos endPos hEnd = some ⟨(len, pos'), hp⟩) :
    bs.toList.drop pos = Bench.DerTree.encodeLen len ++ bs.toList.drop pos' := by
  unfold parseLen at h
  split at h
  · rename_i h0
    dsimp only at h
    split at h
    · rename_i hlt0
      injection h with h; injection h with h; cases h
      have h0lt : bs[pos].toNat < 128 := by simpa [UInt8.lt_iff_toNat_lt] using hlt0
      simp only [Bench.DerTree.encodeLen, h0lt, ↓reduceIte, UInt8.ofNat_toNat,
        List.singleton_append]
      exact drop_eq_cons bs pos (by omega)
    · split at h
      · rename_i hlt0 heq81
        split at h
        · rename_i h1
          split at h
          · rename_i hge
            injection h with h; injection h with h; cases h
            have hb0 : bs[pos] = 0x81 := beq_iff_eq.mp heq81
            have hb1lt := (bs[pos + 1]'(by omega)).toNat_lt
            have hb1ge : 128 ≤ (bs[pos + 1]'(by omega)).toNat := by
              simpa [UInt8.le_iff_toNat_le] using hge
            have hnot128 : ¬ (bs[pos + 1]'(by omega)).toNat < 128 := by omega
            have h256 : (bs[pos + 1]'(by omega)).toNat < 2 ^ 8 := by omega
            simp only [Bench.DerTree.encodeLen, hnot128, h256, ↓reduceIte,
              Bench.be, List.nil_append, List.cons_append]
            rw [Nat.mod_eq_of_lt hb1lt, UInt8.ofNat_toNat]
            rw [drop_eq_cons bs pos (by omega), hb0, drop_eq_cons bs (pos + 1) (by omega)]
          · contradiction
        · contradiction
      · split at h
        · rename_i hlt0 heq81 heq82
          split at h
          · rename_i h2
            split at h
            · rename_i hne0
              injection h with h; injection h with h; cases h
              have hb0 : bs[pos] = 0x82 := beq_iff_eq.mp heq82
              have hb1ne : (bs[pos + 1]'(by omega)).toNat ≠ 0 := by
                intro hz; simp only [bne_iff_ne, ne_eq] at hne0
                apply hne0; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact hz
              have hb1lt := (bs[pos + 1]'(by omega)).toNat_lt
              have hb2lt := (bs[pos + 2]'(by omega)).toNat_lt
              have hn1 : ¬ ((bs[pos + 1]'(by omega)).toNat * 256 +
                  (bs[pos + 2]'(by omega)).toNat < 128) := by omega
              have hn2 : ¬ ((bs[pos + 1]'(by omega)).toNat * 256 +
                  (bs[pos + 2]'(by omega)).toNat < 2 ^ 8) := by omega
              have hlt3 : (bs[pos + 1]'(by omega)).toNat * 256 +
                  (bs[pos + 2]'(by omega)).toNat < 2 ^ 16 := by omega
              simp only [Bench.DerTree.encodeLen, hn1, hn2, hlt3, ↓reduceIte,
                Bench.be, List.nil_append, List.cons_append]
              rw [uint8_ofNat_eq (b := bs[pos + 1]'(by omega)) (by omega),
                  uint8_ofNat_eq (b := bs[pos + 2]'(by omega)) (by omega)]
              rw [drop_eq_cons bs pos (by omega), hb0,
                  drop_eq_cons bs (pos + 1) (by omega),
                  drop_eq_cons bs (pos + 2) (by omega)]
            · contradiction
          · contradiction
        · split at h
          · rename_i hlt0 heq81 heq82 heq83
            split at h
            · rename_i h3
              split at h
              · rename_i hne0
                injection h with h; injection h with h; cases h
                have hb0 : bs[pos] = 0x83 := beq_iff_eq.mp heq83
                have hb1ne : (bs[pos + 1]'(by omega)).toNat ≠ 0 := by
                  intro hz; simp only [bne_iff_ne, ne_eq] at hne0
                  apply hne0; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact hz
                have hb1lt := (bs[pos + 1]'(by omega)).toNat_lt
                have hb2lt := (bs[pos + 2]'(by omega)).toNat_lt
                have hb3lt := (bs[pos + 3]'(by omega)).toNat_lt
                have hn1 : ¬ (((bs[pos + 1]'(by omega)).toNat * 256 +
                    (bs[pos + 2]'(by omega)).toNat) * 256 +
                    (bs[pos + 3]'(by omega)).toNat < 128) := by omega
                have hn2 : ¬ (((bs[pos + 1]'(by omega)).toNat * 256 +
                    (bs[pos + 2]'(by omega)).toNat) * 256 +
                    (bs[pos + 3]'(by omega)).toNat < 2 ^ 8) := by omega
                have hn3 : ¬ (((bs[pos + 1]'(by omega)).toNat * 256 +
                    (bs[pos + 2]'(by omega)).toNat) * 256 +
                    (bs[pos + 3]'(by omega)).toNat < 2 ^ 16) := by omega
                have hlt4 : ((bs[pos + 1]'(by omega)).toNat * 256 +
                    (bs[pos + 2]'(by omega)).toNat) * 256 +
                    (bs[pos + 3]'(by omega)).toNat < 2 ^ 24 := by omega
                simp only [Bench.DerTree.encodeLen, hn1, hn2, hn3, hlt4, ↓reduceIte,
                  Bench.be, List.nil_append, List.cons_append]
                rw [uint8_ofNat_eq (b := bs[pos + 1]'(by omega)) (by omega),
                    uint8_ofNat_eq (b := bs[pos + 2]'(by omega)) (by omega),
                    uint8_ofNat_eq (b := bs[pos + 3]'(by omega)) (by omega)]
                rw [drop_eq_cons bs pos (by omega), hb0,
                    drop_eq_cons bs (pos + 1) (by omega),
                    drop_eq_cons bs (pos + 2) (by omega),
                    drop_eq_cons bs (pos + 3) (by omega)]
              · contradiction
            · contradiction
          · split at h
            · rename_i hlt0 heq81 heq82 heq83 heq84
              split at h
              · rename_i h4
                split at h
                · rename_i hne0
                  injection h with h; injection h with h; cases h
                  have hb0 : bs[pos] = 0x84 := beq_iff_eq.mp heq84
                  have hb1ne : (bs[pos + 1]'(by omega)).toNat ≠ 0 := by
                    intro hz; simp only [bne_iff_ne, ne_eq] at hne0
                    apply hne0; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact hz
                  have hb1lt := (bs[pos + 1]'(by omega)).toNat_lt
                  have hb2lt := (bs[pos + 2]'(by omega)).toNat_lt
                  have hb3lt := (bs[pos + 3]'(by omega)).toNat_lt
                  have hb4lt := (bs[pos + 4]'(by omega)).toNat_lt
                  have hn1 : ¬ ((((bs[pos + 1]'(by omega)).toNat * 256 +
                      (bs[pos + 2]'(by omega)).toNat) * 256 +
                      (bs[pos + 3]'(by omega)).toNat) * 256 +
                      (bs[pos + 4]'(by omega)).toNat < 128) := by omega
                  have hn2 : ¬ ((((bs[pos + 1]'(by omega)).toNat * 256 +
                      (bs[pos + 2]'(by omega)).toNat) * 256 +
                      (bs[pos + 3]'(by omega)).toNat) * 256 +
                      (bs[pos + 4]'(by omega)).toNat < 2 ^ 8) := by omega
                  have hn3 : ¬ ((((bs[pos + 1]'(by omega)).toNat * 256 +
                      (bs[pos + 2]'(by omega)).toNat) * 256 +
                      (bs[pos + 3]'(by omega)).toNat) * 256 +
                      (bs[pos + 4]'(by omega)).toNat < 2 ^ 16) := by omega
                  have hn4 : ¬ ((((bs[pos + 1]'(by omega)).toNat * 256 +
                      (bs[pos + 2]'(by omega)).toNat) * 256 +
                      (bs[pos + 3]'(by omega)).toNat) * 256 +
                      (bs[pos + 4]'(by omega)).toNat < 2 ^ 24) := by omega
                  simp only [Bench.DerTree.encodeLen, hn1, hn2, hn3, hn4, ↓reduceIte,
                    Bench.be, List.nil_append, List.cons_append]
                  rw [uint8_ofNat_eq (b := bs[pos + 1]'(by omega)) (by omega),
                      uint8_ofNat_eq (b := bs[pos + 2]'(by omega)) (by omega),
                      uint8_ofNat_eq (b := bs[pos + 3]'(by omega)) (by omega),
                      uint8_ofNat_eq (b := bs[pos + 4]'(by omega)) (by omega)]
                  rw [drop_eq_cons bs pos (by omega), hb0,
                      drop_eq_cons bs (pos + 1) (by omega),
                      drop_eq_cons bs (pos + 2) (by omega),
                      drop_eq_cons bs (pos + 3) (by omega),
                      drop_eq_cons bs (pos + 4) (by omega)]
                · contradiction
              · contradiction
            · contradiction
  · contradiction

private theorem getElem_of_drop_eq_cons {bs : ByteArray} {i : Nat} {b : UInt8} {tl : List UInt8}
    (h : bs.toList.drop i = b :: tl) (hlt : i < bs.size) :
    bs[i] = b ∧ bs.toList.drop (i + 1) = tl := by
  rw [drop_eq_cons bs i hlt] at h
  exact List.cons.inj h

private theorem parseLen_complete {bs : ByteArray} {pos endPos : Nat} {hEnd : endPos ≤ bs.size}
    {len : Nat} {rest : List UInt8}
    (hlen : len < 2 ^ 32)
    (hdrop : bs.toList.drop pos = Bench.DerTree.encodeLen len ++ rest)
    (hfit : pos + (Bench.DerTree.encodeLen len).length ≤ endPos) :
    ∃ hp, parseLen bs pos endPos hEnd =
      some ⟨(len, pos + (Bench.DerTree.encodeLen len).length), hp⟩ := by
  unfold Bench.DerTree.encodeLen at hdrop hfit ⊢
  split at hdrop
  · rename_i h128
    simp only [h128, ↓reduceIte, List.length_singleton, List.singleton_append] at hdrop hfit ⊢
    have h0 : pos < endPos := by omega
    obtain ⟨hb0, _⟩ := getElem_of_drop_eq_cons hdrop (by omega)
    have hlt0 : bs[pos]'(by omega) < 0x80 := by
      rw [hb0, UInt8.lt_iff_toNat_lt]
      simp; omega
    have htoNat : (bs[pos]'(by omega)).toNat = len := by
      rw [hb0]; simp; omega
    refine ⟨⟨by omega, by omega, hlen⟩, ?_⟩
    unfold parseLen
    simp only [h0, ↓reduceDIte, hlt0, htoNat]
  · split at hdrop
    · rename_i h128 h256
      simp only [h128, h256, ↓reduceIte, Bench.be, List.nil_append, List.cons_append,
        List.length_cons, List.length_nil] at hdrop hfit ⊢
      have h0 : pos < endPos := by omega
      have h1 : pos + 1 < endPos := by omega
      obtain ⟨hb0, hdrop1⟩ := getElem_of_drop_eq_cons hdrop (by omega)
      obtain ⟨hb1, _⟩ := getElem_of_drop_eq_cons hdrop1 (by omega)
      have hnlt0 : ¬ (bs[pos]'(by omega) < 0x80) := by rw [hb0]; decide
      have heq81 : (bs[pos]'(by omega) == 0x81) = true := by rw [hb0]; rfl
      have htoNat1 : (bs[pos + 1]'(by omega)).toNat = len := by
        rw [hb1]; simp; omega
      have hge : bs[pos + 1]'(by omega) ≥ 0x80 := by
        change (0x80 : UInt8) ≤ bs[pos + 1]'(by omega)
        rw [UInt8.le_iff_toNat_le, htoNat1]; change 128 ≤ len; omega
      refine ⟨⟨by omega, by omega, hlen⟩, ?_⟩
      unfold parseLen
      simp only [h0, h1, ↓reduceDIte, hnlt0, heq81, hge, ↓reduceIte, htoNat1]
    · split at hdrop
      · rename_i h128 h256 h16
        simp only [h128, h256, h16, ↓reduceIte, Bench.be, List.nil_append, List.cons_append,
          List.length_cons, List.length_nil] at hdrop hfit ⊢
        have h0 : pos < endPos := by omega
        have h2 : pos + 2 < endPos := by omega
        obtain ⟨hb0, hdrop1⟩ := getElem_of_drop_eq_cons hdrop (by omega)
        obtain ⟨hb1, hdrop2⟩ := getElem_of_drop_eq_cons hdrop1 (by omega)
        obtain ⟨hb2, _⟩ := getElem_of_drop_eq_cons hdrop2 (by omega)
        have hnlt0 : ¬ (bs[pos]'(by omega) < 0x80) := by rw [hb0]; decide
        have hne81 : (bs[pos]'(by omega) == 0x81) = false := by rw [hb0]; rfl
        have heq82 : (bs[pos]'(by omega) == 0x82) = true := by rw [hb0]; rfl
        have ht1 : (bs[pos + 1]'(by omega)).toNat = len / 256 := by
          rw [hb1]; simp; omega
        have ht2 : (bs[pos + 2]'(by omega)).toNat = len % 256 := by
          rw [hb2]; simp
        have hne0 : (bs[pos + 1]'(by omega) != 0) = true := by
          simp only [bne_iff_ne, ne_eq]
          intro hz; have : (bs[pos + 1]'(by omega)).toNat = 0 := by rw [hz]; rfl
          omega
        have hval : (bs[pos + 1]'(by omega)).toNat * 256 + (bs[pos + 2]'(by omega)).toNat = len := by
          omega
        refine ⟨⟨by omega, by omega, hlen⟩, ?_⟩
        unfold parseLen
        simp only [h0, h2, ↓reduceDIte, hnlt0, hne81, heq82, hne0, ↓reduceIte,
          Bool.false_eq_true, hval]
      · split at hdrop
        · rename_i h128 h256 h16 h24
          simp only [h128, h256, h16, h24, ↓reduceIte, Bench.be, List.nil_append, List.cons_append,
            List.length_cons, List.length_nil] at hdrop hfit ⊢
          have h0 : pos < endPos := by omega
          have h3 : pos + 3 < endPos := by omega
          obtain ⟨hb0, hdrop1⟩ := getElem_of_drop_eq_cons hdrop (by omega)
          obtain ⟨hb1, hdrop2⟩ := getElem_of_drop_eq_cons hdrop1 (by omega)
          obtain ⟨hb2, hdrop3⟩ := getElem_of_drop_eq_cons hdrop2 (by omega)
          obtain ⟨hb3, _⟩ := getElem_of_drop_eq_cons hdrop3 (by omega)
          have hnlt0 : ¬ (bs[pos]'(by omega) < 0x80) := by rw [hb0]; decide
          have hne81 : (bs[pos]'(by omega) == 0x81) = false := by rw [hb0]; rfl
          have hne82 : (bs[pos]'(by omega) == 0x82) = false := by rw [hb0]; rfl
          have heq83 : (bs[pos]'(by omega) == 0x83) = true := by rw [hb0]; rfl
          have ht1 : (bs[pos + 1]'(by omega)).toNat = len / 256 / 256 := by
            rw [hb1]; simp; omega
          have ht2 : (bs[pos + 2]'(by omega)).toNat = len / 256 % 256 := by
            rw [hb2]; simp
          have ht3 : (bs[pos + 3]'(by omega)).toNat = len % 256 := by
            rw [hb3]; simp
          have hne0 : (bs[pos + 1]'(by omega) != 0) = true := by
            simp only [bne_iff_ne, ne_eq]
            intro hz; have : (bs[pos + 1]'(by omega)).toNat = 0 := by rw [hz]; rfl
            omega
          have hval : ((bs[pos + 1]'(by omega)).toNat * 256 +
              (bs[pos + 2]'(by omega)).toNat) * 256 +
              (bs[pos + 3]'(by omega)).toNat = len := by omega
          refine ⟨⟨by omega, by omega, hlen⟩, ?_⟩
          unfold parseLen
          simp only [h0, h3, ↓reduceDIte, hnlt0, hne81, hne82, heq83, hne0, ↓reduceIte,
            Bool.false_eq_true, hval]
        · rename_i h128 h256 h16 h24
          simp only [h128, h256, h16, h24, ↓reduceIte, Bench.be, List.nil_append, List.cons_append,
            List.length_cons, List.length_nil] at hdrop hfit ⊢
          have h0 : pos < endPos := by omega
          have h4 : pos + 4 < endPos := by omega
          obtain ⟨hb0, hdrop1⟩ := getElem_of_drop_eq_cons hdrop (by omega)
          obtain ⟨hb1, hdrop2⟩ := getElem_of_drop_eq_cons hdrop1 (by omega)
          obtain ⟨hb2, hdrop3⟩ := getElem_of_drop_eq_cons hdrop2 (by omega)
          obtain ⟨hb3, hdrop4⟩ := getElem_of_drop_eq_cons hdrop3 (by omega)
          obtain ⟨hb4, _⟩ := getElem_of_drop_eq_cons hdrop4 (by omega)
          have hnlt0 : ¬ (bs[pos]'(by omega) < 0x80) := by rw [hb0]; decide
          have hne81 : (bs[pos]'(by omega) == 0x81) = false := by rw [hb0]; rfl
          have hne82 : (bs[pos]'(by omega) == 0x82) = false := by rw [hb0]; rfl
          have hne83 : (bs[pos]'(by omega) == 0x83) = false := by rw [hb0]; rfl
          have heq84 : (bs[pos]'(by omega) == 0x84) = true := by rw [hb0]; rfl
          have ht1 : (bs[pos + 1]'(by omega)).toNat = len / 256 / 256 / 256 := by
            rw [hb1]; simp; omega
          have ht2 : (bs[pos + 2]'(by omega)).toNat = len / 256 / 256 % 256 := by
            rw [hb2]; simp
          have ht3 : (bs[pos + 3]'(by omega)).toNat = len / 256 % 256 := by
            rw [hb3]; simp
          have ht4 : (bs[pos + 4]'(by omega)).toNat = len % 256 := by
            rw [hb4]; simp
          have hne0 : (bs[pos + 1]'(by omega) != 0) = true := by
            simp only [bne_iff_ne, ne_eq]
            intro hz; have : (bs[pos + 1]'(by omega)).toNat = 0 := by rw [hz]; rfl
            omega
          have hval : (((bs[pos + 1]'(by omega)).toNat * 256 +
              (bs[pos + 2]'(by omega)).toNat) * 256 +
              (bs[pos + 3]'(by omega)).toNat) * 256 +
              (bs[pos + 4]'(by omega)).toNat = len := by omega
          refine ⟨⟨by omega, by omega, hlen⟩, ?_⟩
          unfold parseLen
          simp only [h0, h4, ↓reduceDIte, hnlt0, hne81, hne82, hne83, heq84, hne0, ↓reduceIte,
            Bool.false_eq_true, hval]

/-! ## Node and list parsing proofs -/

private theorem encode_length_pos (v : Node) : 0 < (encode v).length := by
  cases v <;> simp [encode, toTree, Bench.DerTree.encode]

mutual
private theorem parseNode_sound {bs : ByteArray} {pos endPos : Nat} {hEnd : endPos ≤ bs.size}
    {v : Node} {pos' : Nat} {hp : pos < pos' ∧ pos' ≤ endPos}
    (h : parseNode bs pos endPos hEnd = some ⟨(v, pos'), hp⟩) :
    Valid v ∧ bs.toList.drop pos = encode v ++ bs.toList.drop pos' := by
  rw [parseNode] at h
  split at h
  · rename_i hPos
    dsimp only at h
    split at h
    · rename_i hTag
      cases hLen : parseLen bs (pos + 1) endPos hEnd with
      | none => rw [hLen] at h; contradiction
      | some res =>
        rcases res with ⟨⟨len, contentStart⟩, hgt, hle, hlen32⟩
        rw [hLen] at h
        dsimp only at h
        split at h
        · rename_i hFit
          have hLenDrop := parseLen_sound hLen
          have hTagValid : (bs[pos]'(by omega)).toNat % 32 ≠ 31 :=
            (uint8_and_1f_ne_iff _).mp hTag
          split at h
          · rename_i hPrim
            injection h with h; injection h with h; cases h
            have hPrimBit : (bs[pos]'(by omega)).toNat / 32 % 2 = 0 :=
              (uint8_and_20_eq_zero_iff _).mp hPrim
            have hExtList : (bs.extract contentStart (contentStart + len)).toList =
                (bs.toList.drop contentStart).take len := by
              rw [toList_extract]; simp
            have hExtLen : (bs.extract contentStart (contentStart + len)).toList.length = len := by
              rw [hExtList, List.length_take, List.length_drop, length_toList]
              omega
            refine ⟨?_, ?_⟩
            · simp only [Valid, toTree, Bench.DerTree.ValidNode]
              exact ⟨hTagValid, hPrimBit, by omega⟩
            · simp only [encode, toTree, Bench.DerTree.encode, hExtLen]
              rw [drop_eq_cons bs pos (by omega), hLenDrop, hExtList]
              simp only [List.cons_append, List.append_assoc]
              congr 1; congr 1
              have hdd : bs.toList.drop (contentStart + len) =
                  (bs.toList.drop contentStart).drop len := by
                rw [List.drop_drop, Nat.add_comm]
              rw [hdd, List.take_append_drop]
          · rename_i hCons
            have hConsBit : (bs[pos]'(by omega)).toNat / 32 % 2 = 1 := by
              have h0 : ¬ ((bs[pos]'(by omega)).toNat / 32 % 2 = 0) := by
                intro hz
                exact hCons ((uint8_and_20_eq_zero_iff _).mpr hz)
              omega
            cases hList : parseList bs contentStart (contentStart + len) (by omega) [] with
            | none => rw [hList] at h; contradiction
            | some cs =>
              rw [hList] at h
              injection h with h; injection h with h; cases h
              obtain ⟨suffix, hcs, hValidList, hDropList⟩ := parseList_sound hList
              simp only [List.reverse_nil, List.nil_append] at hcs
              subst hcs
              have hEncLen : (Bench.DerTree.encodeList (toTreeList cs)).length = len := by
                have hL := congrArg List.length hDropList
                simp only [List.length_drop, List.length_append, length_toList] at hL
                omega
              refine ⟨?_, ?_⟩
              · simp only [Valid, toTree, Bench.DerTree.ValidNode]
                exact ⟨hTagValid, hConsBit, by omega, hValidList⟩
              · simp only [encode, toTree, Bench.DerTree.encode, hEncLen]
                rw [drop_eq_cons bs pos (by omega), hLenDrop, hDropList]
                simp only [List.cons_append, List.append_assoc]
        · contradiction
    · contradiction
  · contradiction
termination_by 2 * (endPos - pos)

private theorem parseList_sound {bs : ByteArray} {pos endPos : Nat} {hEnd : endPos ≤ bs.size}
    {acc cs : List Node}
    (h : parseList bs pos endPos hEnd acc = some cs) :
    ∃ suffix : List Node,
      cs = acc.reverse ++ suffix ∧
      Bench.DerTree.ValidList (toTreeList suffix) ∧
      bs.toList.drop pos = Bench.DerTree.encodeList (toTreeList suffix) ++ bs.toList.drop endPos := by
  rw [parseList] at h
  split at h
  · rename_i heq
    have hpe : pos = endPos := beq_iff_eq.mp heq
    subst hpe
    injection h with h; subst h
    exact ⟨[], by simp, trivial, by simp [toTreeList, Bench.DerTree.encodeList]⟩
  · split at h
    · rename_i hne hlt
      cases hNode : parseNode bs pos endPos hEnd with
      | none => rw [hNode] at h; contradiction
      | some res =>
        rcases res with ⟨⟨n, nextPos⟩, hgt, hle⟩
        rw [hNode] at h
        obtain ⟨hValidN, hDropN⟩ := parseNode_sound hNode
        obtain ⟨suffix, hcs, hValidSuf, hDropSuf⟩ := parseList_sound h
        refine ⟨n :: suffix, ?_, ?_, ?_⟩
        · rw [hcs, List.reverse_cons, List.append_assoc, List.singleton_append]
        · exact ⟨hValidN, hValidSuf⟩
        · simp only [toTreeList, Bench.DerTree.encodeList, List.append_assoc]
          rw [hDropN, hDropSuf]
          rfl
    · contradiction
termination_by 2 * (endPos - pos) + 1
end

private theorem drop_add_of_append {l a b : List UInt8} {pos : Nat}
    (h : l.drop pos = a ++ b) : l.drop (pos + a.length) = b := by
  rw [← List.drop_drop, h, List.drop_left]

mutual
private theorem parseNode_complete (v : Node) {bs : ByteArray} {pos endPos : Nat}
    {hEnd : endPos ≤ bs.size} {rest : List UInt8}
    (hv : Valid v)
    (hdrop : bs.toList.drop pos = encode v ++ rest)
    (hfit : pos + (encode v).length ≤ endPos) :
    ∃ hp, parseNode bs pos endPos hEnd = some ⟨(v, pos + (encode v).length), hp⟩ := by
  match v with
  | .prim t c =>
    simp only [Valid, toTree, Bench.DerTree.ValidNode] at hv
    obtain ⟨ht31, ht0, hclen⟩ := hv
    simp only [encode, toTree, Bench.DerTree.encode, List.cons_append, List.append_assoc] at hdrop
    have hEncLen : (encode (.prim t c)).length =
        1 + (Bench.DerTree.encodeLen c.toList.length).length + c.toList.length := by
      simp [encode, toTree, Bench.DerTree.encode]; omega
    have hPos : pos < endPos := by omega
    obtain ⟨hbPos, hdrop1⟩ := getElem_of_drop_eq_cons hdrop (by omega)
    have hTagCheck : (t &&& 0x1F != 0x1F) = true := (uint8_and_1f_ne_iff t).mpr ht31
    have hPrimCheck : (t &&& 0x20 == 0) = true := (uint8_and_20_eq_zero_iff t).mpr ht0
    obtain ⟨hpLen, hParseLen⟩ := parseLen_complete (hEnd := hEnd) hclen hdrop1 (by omega)
    have hDropContent :
        bs.toList.drop (pos + 1 + (Bench.DerTree.encodeLen c.toList.length).length) =
        c.toList ++ rest :=
      drop_add_of_append hdrop1
    have hContentEnd :
        pos + 1 + (Bench.DerTree.encodeLen c.toList.length).length + c.toList.length =
        pos + (encode (.prim t c)).length := by omega
    have hExtract :
        bs.extract (pos + 1 + (Bench.DerTree.encodeLen c.toList.length).length)
          (pos + 1 + (Bench.DerTree.encodeLen c.toList.length).length + c.toList.length) = c := by
      apply toList_injective
      rw [toList_extract, Nat.add_sub_cancel_left, hDropContent, List.take_left]
    have hFit2 :
        pos + 1 + (Bench.DerTree.encodeLen c.toList.length).length + c.toList.length ≤ endPos := by
      omega
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [parseNode]
    simp only [hPos, ↓reduceDIte, hbPos, hTagCheck, ↓reduceIte, hParseLen, hFit2,
      hPrimCheck, hExtract]
    simp only [hContentEnd]
  | .cons t cs =>
    simp only [Valid, toTree, Bench.DerTree.ValidNode] at hv
    obtain ⟨ht31, ht1, hcslen, hvcs⟩ := hv
    simp only [encode, toTree, Bench.DerTree.encode, List.cons_append, List.append_assoc] at hdrop
    have hEncLen : (encode (.cons t cs)).length =
        1 + (Bench.DerTree.encodeLen (Bench.DerTree.encodeList (toTreeList cs)).length).length +
        (Bench.DerTree.encodeList (toTreeList cs)).length := by
      simp [encode, toTree, Bench.DerTree.encode]; omega
    have hPos : pos < endPos := by omega
    obtain ⟨hbPos, hdrop1⟩ := getElem_of_drop_eq_cons hdrop (by omega)
    have hTagCheck : (t &&& 0x1F != 0x1F) = true := (uint8_and_1f_ne_iff t).mpr ht31
    have hConsCheck : (t &&& 0x20 == 0) = false := by
      cases h : (t &&& 0x20 == 0)
      · rfl
      · have := (uint8_and_20_eq_zero_iff t).mp h; omega
    obtain ⟨hpLen, hParseLen⟩ := parseLen_complete (hEnd := hEnd) hcslen hdrop1 (by omega)
    have hDropContent :
        bs.toList.drop (pos + 1 +
          (Bench.DerTree.encodeLen (Bench.DerTree.encodeList (toTreeList cs)).length).length) =
        Bench.DerTree.encodeList (toTreeList cs) ++ rest :=
      drop_add_of_append hdrop1
    have hContentEnd :
        pos + 1 +
          (Bench.DerTree.encodeLen (Bench.DerTree.encodeList (toTreeList cs)).length).length +
          (Bench.DerTree.encodeList (toTreeList cs)).length =
        pos + (encode (.cons t cs)).length := by omega
    have hFit2 :
        pos + 1 +
          (Bench.DerTree.encodeLen (Bench.DerTree.encodeList (toTreeList cs)).length).length +
          (Bench.DerTree.encodeList (toTreeList cs)).length ≤ endPos := by omega
    have hParseList := parseList_complete cs (bs := bs)
      (pos := pos + 1 +
        (Bench.DerTree.encodeLen (Bench.DerTree.encodeList (toTreeList cs)).length).length)
      (endPos := pos + 1 +
        (Bench.DerTree.encodeLen (Bench.DerTree.encodeList (toTreeList cs)).length).length +
        (Bench.DerTree.encodeList (toTreeList cs)).length)
      (hEnd := by omega) (rest := rest) [] hvcs hDropContent rfl
    simp only [List.reverse_nil, List.nil_append] at hParseList
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [parseNode]
    simp only [hPos, ↓reduceDIte, hbPos, hTagCheck, ↓reduceIte, hParseLen, hFit2, hConsCheck,
      Bool.false_eq_true, hParseList]
    simp only [hContentEnd]

private theorem parseList_complete (vs : List Node) {bs : ByteArray} {pos endPos : Nat}
    {hEnd : endPos ≤ bs.size} {rest : List UInt8} (acc : List Node)
    (hv : Bench.DerTree.ValidList (toTreeList vs))
    (hdrop : bs.toList.drop pos = Bench.DerTree.encodeList (toTreeList vs) ++ rest)
    (hend : endPos = pos + (Bench.DerTree.encodeList (toTreeList vs)).length) :
    parseList bs pos endPos hEnd acc = some (acc.reverse ++ vs) := by
  match vs with
  | [] =>
    simp only [toTreeList, Bench.DerTree.encodeList, List.length_nil, Nat.add_zero] at hend
    subst hend
    rw [parseList]
    simp
  | n :: ns =>
    obtain ⟨hvn, hvns⟩ := hv
    simp only [toTreeList, Bench.DerTree.encodeList, List.append_assoc, List.length_append] at hdrop hend
    have hnPos : 0 < (encode n).length := encode_length_pos n
    have hne : (pos == endPos) = false := beq_false_of_ne (by
      change pos ≠ endPos
      have : (Bench.DerTree.encode (toTree n)).length = (encode n).length := rfl
      omega)
    have hlt : pos < endPos := by
      have : (Bench.DerTree.encode (toTree n)).length = (encode n).length := rfl
      omega
    have hfitN : pos + (encode n).length ≤ endPos := by
      have : (Bench.DerTree.encode (toTree n)).length = (encode n).length := rfl
      omega
    obtain ⟨hpN, hParseN⟩ := parseNode_complete n (hEnd := hEnd) hvn hdrop hfitN
    have hdropNext : bs.toList.drop (pos + (encode n).length) =
        Bench.DerTree.encodeList (toTreeList ns) ++ rest :=
      drop_add_of_append hdrop
    have hendNext : endPos = (pos + (encode n).length) +
        (Bench.DerTree.encodeList (toTreeList ns)).length := by
      have : (Bench.DerTree.encode (toTree n)).length = (encode n).length := rfl
      omega
    have hParseRest := parseList_complete ns (bs := bs) (pos := pos + (encode n).length)
      (endPos := endPos) (hEnd := hEnd) (rest := rest) (n :: acc) hvns hdropNext hendNext
    rw [parseList]
    simp only [hne, Bool.false_eq_true, ↓reduceIte, hlt, ↓reduceDIte, hParseN, hParseRest,
      List.reverse_cons, List.append_assoc, List.singleton_append]
end

/-! ## Top-level specification theorems -/

theorem parse_sound {bs : ByteArray} {v : T} {n : Nat}
    (h : parse bs = some (v, n)) : Valid v ∧ bs.toList = encode v ++ bs.toList.drop n := by
  unfold parse at h
  cases hNode : parseNode bs 0 bs.size (Nat.le_refl _) with
  | none => rw [hNode] at h; contradiction
  | some res =>
    rcases res with ⟨⟨v', n'⟩, hp⟩
    rw [hNode] at h
    injection h with h; injection h with hv hn
    subst hv; subst hn
    have ⟨hValid, hDrop⟩ := parseNode_sound hNode
    simpa using ⟨hValid, hDrop⟩

theorem parse_complete {v : T} (bs : ByteArray) (rest : List UInt8) (hv : Valid v)
    (he : bs.toList = encode v ++ rest) : parse bs = some (v, (encode v).length) := by
  have hdrop : bs.toList.drop 0 = encode v ++ rest := by simpa using he
  have hfit : 0 + (encode v).length ≤ bs.size := by
    have hlen := congrArg List.length he
    rw [length_toList, List.length_append] at hlen
    omega
  obtain ⟨hp, hNode⟩ := parseNode_complete v (hEnd := Nat.le_refl bs.size) hv hdrop hfit
  unfold parse
  rw [hNode]
  simp

end Submission.DerTreeFast
