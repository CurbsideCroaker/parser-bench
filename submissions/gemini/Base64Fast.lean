import Bench.Spec.Base64Fast

namespace Submission.Base64Fast
open Bench.Base64Fast

/-! ### Decoder implementation -/

private def decSym (b : UInt8) : UInt8 :=
  if 65 ≤ b && b ≤ 90 then b - 65
  else if 97 ≤ b && b ≤ 122 then b - 71
  else if 48 ≤ b && b ≤ 57 then b + 4
  else if b == 43 then 62
  else if b == 47 then 63
  else 255

private def decTable : ByteArray :=
  ByteArray.mk (Array.ofFn (n := 256) fun i => decSym (UInt8.ofNat i.val))

private theorem decTable_size : decTable.size = 256 := by
  simp [decTable, ByteArray.size]

private theorem decTable_lt (b : UInt8) : b.toUSize.toNat < decTable.size := by
  rw [decTable_size, UInt8.toNat_toUSize]
  exact b.toNat_lt

private def parseLoop (bs : ByteArray) (i : Nat) (out : ByteArray) : Option (ByteArray × Nat) :=
  if h4 : i + 4 < bs.size then
    let c0 := bs.get i (by omega)
    let c1 := bs.get (i + 1) (by omega)
    let c2 := bs.get (i + 2) (by omega)
    let c3 := bs.get (i + 3) (by omega)
    let v0 := decTable.uget c0.toUSize (decTable_lt c0)
    let v1 := decTable.uget c1.toUSize (decTable_lt c1)
    let v2 := decTable.uget c2.toUSize (decTable_lt c2)
    let v3 := decTable.uget c3.toUSize (decTable_lt c3)
    if (v0 ||| v1 ||| v2 ||| v3) < 64 then
      let b0 := (v0 <<< 2) ||| (v1 >>> 4)
      let b1 := (v1 <<< 4) ||| (v2 >>> 2)
      let b2 := (v2 <<< 6) ||| v3
      let out := ((out.push b0).push b1).push b2
      parseLoop bs (i + 4) out
    else if c0 == 10 then
      some (out, i + 1)
    else if c3 == 61 && bs.get (i + 4) h4 == 10 then
      if c2 == 61 then
        if v0 < 64 && v1 < 64 && (v1 &&& 15) == 0 then
          some (out.push ((v0 <<< 2) ||| (v1 >>> 4)), i + 5)
        else
          none
      else if v0 < 64 && v1 < 64 && v2 < 64 && (v2 &&& 3) == 0 then
        some ((out.push ((v0 <<< 2) ||| (v1 >>> 4))).push ((v1 <<< 4) ||| (v2 >>> 2)), i + 5)
      else
        none
    else
      none
  else if h0 : i < bs.size then
    if bs.get i h0 == 10 then
      some (out, i + 1)
    else
      none
  else
    none
termination_by bs.size - i

def parse : ByteArray → Option (T × Nat) :=
  fun bs => parseLoop bs 0 ByteArray.empty

/-! ### ByteArray / List bridge lemmas -/

private theorem byteArray_toList_loop_eq (bs : ByteArray) (i : Nat) (r : List UInt8) :
    ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
  rw [ByteArray.toList.loop.eq_def]
  split
  · next h =>
    have hlt : i < bs.data.size := h
    have hlt' : i < bs.data.toList.length := by simpa using hlt
    have hget : bs.get! i = bs.data.toList[i]'hlt' := by
      cases bs with
      | mk data =>
        change data[i]! = data.toList[i]'hlt'
        rw [getElem!_pos data i hlt, Array.getElem_toList]
    rw [byteArray_toList_loop_eq bs (i + 1) (bs.get! i :: r)]
    rw [List.drop_eq_getElem_cons hlt', hget]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
  · next h =>
    have hge : bs.data.toList.length ≤ i := by
      rw [Array.length_toList, ByteArray.size_data]
      exact Nat.le_of_not_lt h
    rw [List.drop_eq_nil_of_le hge, List.append_nil]
termination_by bs.size - i

private theorem byteArray_toList_eq_data_toList (bs : ByteArray) :
    bs.toList = bs.data.toList := by
  unfold ByteArray.toList
  rw [byteArray_toList_loop_eq]
  simp only [List.reverse_nil, List.nil_append, List.drop_zero]

private theorem byteArray_toList_length (bs : ByteArray) :
    bs.toList.length = bs.size := by
  rw [byteArray_toList_eq_data_toList]
  simp only [Array.length_toList, ByteArray.size]

private theorem byteArray_toList_push (bs : ByteArray) (b : UInt8) :
    (bs.push b).toList = bs.toList ++ [b] := by
  rw [byteArray_toList_eq_data_toList, byteArray_toList_eq_data_toList, ByteArray.data_push]
  exact Array.toList_push

private theorem byteArray_get_eq_toList_get (bs : ByteArray) (i : Nat) (h : i < bs.size) :
    bs.get i h = bs.toList[i]'(by rw [byteArray_toList_length]; exact h) := by
  cases bs with
  | mk data =>
    simp only [ByteArray.get, byteArray_toList_eq_data_toList, Array.getElem_toList]

private theorem byteArray_toList_drop_succ (bs : ByteArray) (i : Nat) (h : i < bs.size) :
    bs.toList.drop i = bs.get i h :: bs.toList.drop (i + 1) := by
  have h' : i < bs.toList.length := by rw [byteArray_toList_length]; exact h
  rw [List.drop_eq_getElem_cons h', byteArray_get_eq_toList_get bs i h]

private theorem byteArray_ext_toList {a b : ByteArray} (h : a.toList = b.toList) : a = b := by
  rw [byteArray_toList_eq_data_toList, byteArray_toList_eq_data_toList] at h
  exact ByteArray.ext (Array.toList_inj.mp h)

/-! ### Lookup table and alphabet lemmas -/

private theorem decTable_uget (b : UInt8) :
    decTable.uget b.toUSize (decTable_lt b) = decSym b := by
  simp [decTable, ByteArray.uget, Array.ugetElem_eq_getElem, UInt8.toNat_toUSize]

private theorem decSym_sym_fin :
    ∀ x : Fin 64, decSym (Bench.Base64Line.sym x.val) = UInt8.ofNat x.val := by
  decide

private theorem decSym_sym (n : Nat) (hn : n < 64) :
    decSym (Bench.Base64Line.sym n) = UInt8.ofNat n :=
  decSym_sym_fin ⟨n, hn⟩

private theorem sym_of_decSym_lt_all :
    ∀ b : UInt8, decSym b < 64 → Bench.Base64Line.sym (decSym b).toNat = b := by
  decide

private theorem sym_of_decSym_lt {b : UInt8} (h : decSym b < 64) :
    Bench.Base64Line.sym (decSym b).toNat = b :=
  sym_of_decSym_lt_all b h

private theorem sym_ne_10 (n : Nat) : Bench.Base64Line.sym n ≠ 10 := by
  unfold Bench.Base64Line.sym
  split
  · intro h; have := congrArg UInt8.toNat h; simp [UInt8.toNat_ofNat] at this; omega
  · split
    · intro h; have := congrArg UInt8.toNat h; simp [UInt8.toNat_ofNat] at this; omega
    · split
      · intro h; have := congrArg UInt8.toNat h; simp [UInt8.toNat_ofNat] at this; omega
      · split <;> decide

private theorem sym_ne_61 (n : Nat) : Bench.Base64Line.sym n ≠ 61 := by
  unfold Bench.Base64Line.sym
  split
  · intro h; have := congrArg UInt8.toNat h; simp [UInt8.toNat_ofNat] at this; omega
  · split
    · intro h; have := congrArg UInt8.toNat h; simp [UInt8.toNat_ofNat] at this; omega
    · split
      · intro h; have := congrArg UInt8.toNat h; simp [UInt8.toNat_ofNat] at this; omega
      · split <;> decide

private theorem decSym_10 : decSym 10 = 255 := rfl
private theorem decSym_61 : decSym 61 = 255 := rfl

/-! ### Bitwise packing / unpacking lemmas -/

private theorem nat_mul_two_pow_or (a b k : Nat) (hb : b < 2 ^ k) :
    (a * 2 ^ k) ||| b = a * 2 ^ k + b := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, Nat.mul_comm a (2 ^ k)]
  have h1 := Nat.testBit_two_pow_mul_add a (b := 0) (Nat.two_pow_pos k) j
  have h2 := Nat.testBit_two_pow_mul_add a hb j
  simp only [Nat.add_zero, Nat.zero_testBit] at h1
  rw [h1, h2]
  by_cases hj : j < k
  · simp [hj]
  · simp only [hj, ↓reduceIte]
    have hb0 : b.testBit j = false := by
      apply Nat.testBit_lt_two_pow
      exact Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hj))
    simp [hb0]

private theorem lor_lt_64_iff_2 (a b : UInt8) :
    (a ||| b) < 64 ↔ a < 64 ∧ b < 64 := by
  simp only [UInt8.lt_iff_toNat_lt, UInt8.toNat_or]
  constructor
  · intro h
    have h1 := Nat.left_le_or (n := a.toNat) (m := b.toNat)
    have h2 := Nat.right_le_or (n := a.toNat) (m := b.toNat)
    exact ⟨Nat.lt_of_le_of_lt h1 h, Nat.lt_of_le_of_lt h2 h⟩
  · rintro ⟨ha, hb⟩
    exact Nat.or_lt_two_pow (n := 6) ha hb

private theorem lor4_lt_64_iff (v0 v1 v2 v3 : UInt8) :
    (v0 ||| v1 ||| v2 ||| v3) < 64 ↔ v0 < 64 ∧ v1 < 64 ∧ v2 < 64 ∧ v3 < 64 := by
  simp only [lor_lt_64_iff_2, and_assoc]

private theorem uint8_lt_64_toNat {v : UInt8} (h : v < 64) : v.toNat < 64 :=
  UInt8.lt_iff_toNat_lt.mp h

private theorem pack0_toNat {v0 v1 : UInt8} (h0 : v0 < 64) (h1 : v1 < 64) :
    ((v0 <<< 2) ||| (v1 >>> 4)).toNat = v0.toNat * 4 + v1.toNat / 16 := by
  have h0' : v0.toNat < 64 := uint8_lt_64_toNat h0
  have h1' : v1.toNat < 64 := uint8_lt_64_toNat h1
  rw [UInt8.toNat_or, UInt8.toNat_shiftLeft, UInt8.toNat_shiftRight]
  have hs0 : (v0.toNat <<< (2 % 8)) % 2 ^ 8 = v0.toNat * 4 := by
    rw [Nat.shiftLeft_eq]; change (v0.toNat * 4) % 256 = v0.toNat * 4; omega
  have hs1 : v1.toNat >>> (4 % 8) = v1.toNat / 16 := by
    rw [Nat.shiftRight_eq_div_pow]
  change ((v0.toNat <<< (2 % 8)) % 2 ^ 8) ||| (v1.toNat >>> (4 % 8)) = _
  rw [hs0, hs1]
  exact nat_mul_two_pow_or v0.toNat (v1.toNat / 16) 2 (by omega)

private theorem pack1_toNat {v1 v2 : UInt8} (h2 : v2 < 64) :
    ((v1 <<< 4) ||| (v2 >>> 2)).toNat = (v1.toNat % 16) * 16 + v2.toNat / 4 := by
  have h2' : v2.toNat < 64 := uint8_lt_64_toNat h2
  rw [UInt8.toNat_or, UInt8.toNat_shiftLeft, UInt8.toNat_shiftRight]
  have hs1 : (v1.toNat <<< (4 % 8)) % 2 ^ 8 = (v1.toNat % 16) * 16 := by
    rw [Nat.shiftLeft_eq]; change (v1.toNat * 16) % 256 = (v1.toNat % 16) * 16; omega
  have hs2 : v2.toNat >>> (2 % 8) = v2.toNat / 4 := by
    rw [Nat.shiftRight_eq_div_pow]
  change ((v1.toNat <<< (4 % 8)) % 2 ^ 8) ||| (v2.toNat >>> (2 % 8)) = _
  rw [hs1, hs2]
  exact nat_mul_two_pow_or (v1.toNat % 16) (v2.toNat / 4) 4 (by omega)

private theorem pack2_toNat {v2 v3 : UInt8} (h3 : v3 < 64) :
    ((v2 <<< 6) ||| v3).toNat = (v2.toNat % 4) * 64 + v3.toNat := by
  have h3' : v3.toNat < 64 := uint8_lt_64_toNat h3
  rw [UInt8.toNat_or, UInt8.toNat_shiftLeft]
  have hs2 : (v2.toNat <<< (6 % 8)) % 2 ^ 8 = (v2.toNat % 4) * 64 := by
    rw [Nat.shiftLeft_eq]; change (v2.toNat * 64) % 256 = (v2.toNat % 4) * 64; omega
  change ((v2.toNat <<< (6 % 8)) % 2 ^ 8) ||| v3.toNat = _
  rw [hs2]
  exact nat_mul_two_pow_or (v2.toNat % 4) v3.toNat 6 (by omega)

private theorem and_15_toNat (v : UInt8) : (v &&& 15).toNat = v.toNat % 16 := by
  rw [UInt8.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod v.toNat 4

private theorem and_3_toNat (v : UInt8) : (v &&& 3).toNat = v.toNat % 4 := by
  rw [UInt8.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod v.toNat 2

/-! ### Soundness -/

private theorem parseLoop_sound (bs : ByteArray) (i : Nat) (out : ByteArray)
    {v : ByteArray} {n : Nat}
    (h : parseLoop bs i out = some (v, n)) :
    ∃ suf : List UInt8, v.toList = out.toList ++ suf ∧
      bs.toList.drop i = Bench.Base64Line.encode suf ++ bs.toList.drop n := by
  unfold parseLoop at h
  split at h
  · next h4 =>
    dsimp only at h
    rw [decTable_uget, decTable_uget, decTable_uget, decTable_uget] at h
    split at h
    · next hlt =>
      have ⟨hv0, hv1, hv2, hv3⟩ := (lor4_lt_64_iff _ _ _ _).mp hlt
      let c0 := bs.get i (by omega)
      let c1 := bs.get (i + 1) (by omega)
      let c2 := bs.get (i + 2) (by omega)
      let c3 := bs.get (i + 3) (by omega)
      let v0 := decSym c0
      let v1 := decSym c1
      let v2 := decSym c2
      let v3 := decSym c3
      let b0 := (v0 <<< 2) ||| (v1 >>> 4)
      let b1 := (v1 <<< 4) ||| (v2 >>> 2)
      let b2 := (v2 <<< 6) ||| v3
      obtain ⟨suf', hv', hdrop'⟩ := parseLoop_sound bs (i + 4) (((out.push b0).push b1).push b2) h
      refine ⟨b0 :: b1 :: b2 :: suf', ?_, ?_⟩
      · rw [hv', byteArray_toList_push, byteArray_toList_push, byteArray_toList_push]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      · have hb0 : b0.toNat = v0.toNat * 4 + v1.toNat / 16 := pack0_toNat hv0 hv1
        have hb1 : b1.toNat = (v1.toNat % 16) * 16 + v2.toNat / 4 := pack1_toNat hv2
        have hb2 : b2.toNat = (v2.toNat % 4) * 64 + v3.toNat := pack2_toNat hv3
        have hv0' : v0.toNat < 64 := uint8_lt_64_toNat hv0
        have hv1' : v1.toNat < 64 := uint8_lt_64_toNat hv1
        have hv2' : v2.toNat < 64 := uint8_lt_64_toNat hv2
        have hv3' : v3.toNat < 64 := uint8_lt_64_toNat hv3
        have hc0 : Bench.Base64Line.sym (b0.toNat / 4) = c0 := by
          have : b0.toNat / 4 = v0.toNat := by omega
          rw [this]; exact sym_of_decSym_lt hv0
        have hc1 : Bench.Base64Line.sym (b0.toNat % 4 * 16 + b1.toNat / 16) = c1 := by
          have : b0.toNat % 4 * 16 + b1.toNat / 16 = v1.toNat := by omega
          rw [this]; exact sym_of_decSym_lt hv1
        have hc2 : Bench.Base64Line.sym (b1.toNat % 16 * 4 + b2.toNat / 64) = c2 := by
          have : b1.toNat % 16 * 4 + b2.toNat / 64 = v2.toNat := by omega
          rw [this]; exact sym_of_decSym_lt hv2
        have hc3 : Bench.Base64Line.sym (b2.toNat % 64) = c3 := by
          have : b2.toNat % 64 = v3.toNat := by omega
          rw [this]; exact sym_of_decSym_lt hv3
        rw [byteArray_toList_drop_succ bs i (by omega),
            byteArray_toList_drop_succ bs (i + 1) (by omega),
            byteArray_toList_drop_succ bs (i + 2) (by omega),
            byteArray_toList_drop_succ bs (i + 3) (by omega),
            hdrop']
        simp only [Bench.Base64Line.encode, Bench.Base64Line.enc, List.cons_append,
                   hc0, hc1, hc2, hc3]
        rfl
    · next hlt =>
      split at h
      · next hc0 =>
        simp only [beq_iff_eq] at hc0
        cases h
        refine ⟨[], by simp, ?_⟩
        rw [byteArray_toList_drop_succ bs i (by omega)]
        simp [Bench.Base64Line.encode, Bench.Base64Line.enc, hc0]
      · next hc0 =>
        split at h
        · next hpad =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hpad
          obtain ⟨hc3, hc4⟩ := hpad
          split at h
          · next hc2 =>
            simp only [beq_iff_eq] at hc2
            split at h
            · next hok =>
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
              obtain ⟨⟨hv0, hv1⟩, hmod⟩ := hok
              cases h
              let c0 := bs.get i (by omega)
              let c1 := bs.get (i + 1) (by omega)
              let v0 := decSym c0
              let v1 := decSym c1
              let b0 := (v0 <<< 2) ||| (v1 >>> 4)
              refine ⟨[b0], by rw [byteArray_toList_push], ?_⟩
              have hb0 : b0.toNat = v0.toNat * 4 + v1.toNat / 16 := pack0_toNat hv0 hv1
              have hmod' : v1.toNat % 16 = 0 := by
                have := congrArg UInt8.toNat hmod
                rw [and_15_toNat] at this
                exact this
              have hv0' : v0.toNat < 64 := uint8_lt_64_toNat hv0
              have hv1' : v1.toNat < 64 := uint8_lt_64_toNat hv1
              have hsym0 : Bench.Base64Line.sym (b0.toNat / 4) = c0 := by
                have : b0.toNat / 4 = v0.toNat := by omega
                rw [this]; exact sym_of_decSym_lt hv0
              have hsym1 : Bench.Base64Line.sym (b0.toNat % 4 * 16) = c1 := by
                have : b0.toNat % 4 * 16 = v1.toNat := by omega
                rw [this]; exact sym_of_decSym_lt hv1
              rw [byteArray_toList_drop_succ bs i (by omega),
                  byteArray_toList_drop_succ bs (i + 1) (by omega),
                  byteArray_toList_drop_succ bs (i + 2) (by omega),
                  byteArray_toList_drop_succ bs (i + 3) (by omega),
                  byteArray_toList_drop_succ bs (i + 4) h4]
              simp only [Bench.Base64Line.encode, Bench.Base64Line.enc, Bench.Base64Line.pad,
                         List.cons_append, List.nil_append, hsym0, hsym1, hc2, hc3, hc4]
              rfl
            · cases h
          · next hc2 =>
            split at h
            · next hok =>
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
              obtain ⟨⟨⟨hv0, hv1⟩, hv2⟩, hmod⟩ := hok
              cases h
              let c0 := bs.get i (by omega)
              let c1 := bs.get (i + 1) (by omega)
              let c2 := bs.get (i + 2) (by omega)
              let v0 := decSym c0
              let v1 := decSym c1
              let v2 := decSym c2
              let b0 := (v0 <<< 2) ||| (v1 >>> 4)
              let b1 := (v1 <<< 4) ||| (v2 >>> 2)
              refine ⟨[b0, b1], by rw [byteArray_toList_push, byteArray_toList_push]; simp only [List.append_assoc, List.cons_append, List.nil_append]; rfl, ?_⟩
              have hb0 : b0.toNat = v0.toNat * 4 + v1.toNat / 16 := pack0_toNat hv0 hv1
              have hb1 : b1.toNat = (v1.toNat % 16) * 16 + v2.toNat / 4 := pack1_toNat hv2
              have hmod' : v2.toNat % 4 = 0 := by
                have := congrArg UInt8.toNat hmod
                rw [and_3_toNat] at this
                exact this
              have hv0' : v0.toNat < 64 := uint8_lt_64_toNat hv0
              have hv1' : v1.toNat < 64 := uint8_lt_64_toNat hv1
              have hv2' : v2.toNat < 64 := uint8_lt_64_toNat hv2
              have hsym0 : Bench.Base64Line.sym (b0.toNat / 4) = c0 := by
                have : b0.toNat / 4 = v0.toNat := by omega
                rw [this]; exact sym_of_decSym_lt hv0
              have hsym1 : Bench.Base64Line.sym (b0.toNat % 4 * 16 + b1.toNat / 16) = c1 := by
                have : b0.toNat % 4 * 16 + b1.toNat / 16 = v1.toNat := by omega
                rw [this]; exact sym_of_decSym_lt hv1
              have hsym2 : Bench.Base64Line.sym (b1.toNat % 16 * 4) = c2 := by
                have : b1.toNat % 16 * 4 = v2.toNat := by omega
                rw [this]; exact sym_of_decSym_lt hv2
              rw [byteArray_toList_drop_succ bs i (by omega),
                  byteArray_toList_drop_succ bs (i + 1) (by omega),
                  byteArray_toList_drop_succ bs (i + 2) (by omega),
                  byteArray_toList_drop_succ bs (i + 3) (by omega),
                  byteArray_toList_drop_succ bs (i + 4) h4]
              simp only [Bench.Base64Line.encode, Bench.Base64Line.enc, Bench.Base64Line.pad,
                         List.cons_append, List.nil_append, hsym0, hsym1, hsym2, hc3, hc4]
              rfl
            · cases h
        · cases h
  · next h4 =>
    split at h
    · next h0 =>
      split at h
      · next hc0 =>
        simp only [beq_iff_eq] at hc0
        cases h
        refine ⟨[], by simp, ?_⟩
        rw [byteArray_toList_drop_succ bs i h0]
        simp [Bench.Base64Line.encode, Bench.Base64Line.enc, hc0]
      · cases h
    · cases h
termination_by bs.size - i

theorem parse_sound {bs : ByteArray} {v : T} {n : Nat}
    (h : parse bs = some (v, n)) : Valid v ∧ bs.toList = encode v ++ bs.toList.drop n := by
  obtain ⟨suf, hv, hdrop⟩ := parseLoop_sound bs 0 ByteArray.empty h
  simp only [ByteArray.toList_empty, List.nil_append, List.drop_zero] at hv hdrop
  refine ⟨trivial, ?_⟩
  simpa [encode, hv] using hdrop

/-! ### Completeness -/

private theorem drop_head_get {bs : ByteArray} {i : Nat} {x : UInt8} {xs : List UInt8}
    (h : bs.toList.drop i = x :: xs) :
    ∃ hi : i < bs.size, bs.get i hi = x ∧ bs.toList.drop (i + 1) = xs := by
  have hlen : i < bs.size := by
    have := congrArg List.length h
    simp [byteArray_toList_length] at this
    omega
  rw [byteArray_toList_drop_succ bs i hlen] at h
  cases h
  exact ⟨hlen, rfl, rfl⟩

private theorem parseLoop_complete (bs : ByteArray) (i : Nat) (out : ByteArray)
    (suf rest : List UInt8)
    (he : bs.toList.drop i = Bench.Base64Line.encode suf ++ rest) :
    ∃ v : ByteArray, v.toList = out.toList ++ suf ∧
      parseLoop bs i out = some (v, i + (Bench.Base64Line.encode suf).length) := by
  match suf with
  | [] =>
    simp only [Bench.Base64Line.encode, Bench.Base64Line.enc, List.nil_append,
               List.cons_append] at he
    obtain ⟨h0, hc0, _⟩ := drop_head_get he
    refine ⟨out, by simp, ?_⟩
    unfold parseLoop
    by_cases h4 : i + 4 < bs.size
    · simp only [h4, ↓reduceDIte, decTable_uget]
      have hc0' : bs.get i (by omega) = 10 := hc0
      rw [hc0', decSym_10]
      have hnot : ¬ ((255 ||| decSym (bs.get (i + 1) (by omega)) |||
                      decSym (bs.get (i + 2) (by omega)) |||
                      decSym (bs.get (i + 3) (by omega))) < 64) := by
        rw [lor4_lt_64_iff]
        rintro ⟨h255, _⟩
        exact absurd h255 (by decide)
      simp [hnot, Bench.Base64Line.encode, Bench.Base64Line.enc]
    · simp [h4, h0, hc0, Bench.Base64Line.encode, Bench.Base64Line.enc]
  | [a] =>
    simp only [Bench.Base64Line.encode, Bench.Base64Line.enc, Bench.Base64Line.pad,
               List.cons_append, List.nil_append] at he
    obtain ⟨h0, hc0, he1⟩ := drop_head_get he
    obtain ⟨h1, hc1, he2⟩ := drop_head_get he1
    obtain ⟨h2, hc2, he3⟩ := drop_head_get he2
    obtain ⟨h3, hc3, he4⟩ := drop_head_get he3
    obtain ⟨h4, hc4, _⟩ := drop_head_get he4
    have ha := a.toNat_lt
    have hv0 : decSym (bs.get i (by omega)) = UInt8.ofNat (a.toNat / 4) := by
      rw [hc0]; exact decSym_sym (a.toNat / 4) (by omega)
    have hv1 : decSym (bs.get (i + 1) (by omega)) = UInt8.ofNat (a.toNat % 4 * 16) := by
      rw [hc1]; exact decSym_sym (a.toNat % 4 * 16) (by omega)
    have hlt0 : UInt8.ofNat (a.toNat / 4) < 64 := by
      rw [UInt8.lt_iff_toNat_lt]; simp [UInt8.toNat_ofNat]; omega
    have hlt1 : UInt8.ofNat (a.toNat % 4 * 16) < 64 := by
      rw [UInt8.lt_iff_toNat_lt]; simp [UInt8.toNat_ofNat]; omega
    have hnot_lor : ¬ ((UInt8.ofNat (a.toNat / 4) ||| UInt8.ofNat (a.toNat % 4 * 16) ||| 255 ||| 255) < 64) := by
      rw [lor4_lt_64_iff]
      rintro ⟨_, _, h255, _⟩
      exact absurd h255 (by decide)
    have hne10 : bs.get i (by omega) ≠ 10 := by
      rw [hc0]; exact sym_ne_10 _
    have hand15 : (UInt8.ofNat (a.toNat % 4 * 16) &&& 15) = 0 := by
      apply UInt8.toNat_inj.mp
      rw [and_15_toNat]
      simp [UInt8.toNat_ofNat]
    have hpack0 : (UInt8.ofNat (a.toNat / 4) <<< 2) ||| (UInt8.ofNat (a.toNat % 4 * 16) >>> 4) = a := by
      apply UInt8.toNat_inj.mp
      rw [pack0_toNat hlt0 hlt1]
      simp [UInt8.toNat_ofNat]; omega
    refine ⟨out.push a, by rw [byteArray_toList_push], ?_⟩
    unfold parseLoop
    simp only [h4, ↓reduceDIte, decTable_uget, hv0, hv1, hc2, hc3, hc4, decSym_61,
               hnot_lor, ↓reduceIte, beq_iff_eq, hne10, hlt0, hlt1, hand15, hpack0,
               Bool.and_true, decide_true, beq_self_eq_true,
               Bench.Base64Line.encode, Bench.Base64Line.enc,
               List.length_append, List.length_cons, List.length_nil]
  | [a, b] =>
    simp only [Bench.Base64Line.encode, Bench.Base64Line.enc, Bench.Base64Line.pad,
               List.cons_append, List.nil_append] at he
    obtain ⟨h0, hc0, he1⟩ := drop_head_get he
    obtain ⟨h1, hc1, he2⟩ := drop_head_get he1
    obtain ⟨h2, hc2, he3⟩ := drop_head_get he2
    obtain ⟨h3, hc3, he4⟩ := drop_head_get he3
    obtain ⟨h4, hc4, _⟩ := drop_head_get he4
    have ha := a.toNat_lt
    have hb := b.toNat_lt
    have hv0 : decSym (bs.get i (by omega)) = UInt8.ofNat (a.toNat / 4) := by
      rw [hc0]; exact decSym_sym _ (by omega)
    have hv1 : decSym (bs.get (i + 1) (by omega)) = UInt8.ofNat (a.toNat % 4 * 16 + b.toNat / 16) := by
      rw [hc1]; exact decSym_sym _ (by omega)
    have hv2 : decSym (bs.get (i + 2) (by omega)) = UInt8.ofNat (b.toNat % 16 * 4) := by
      rw [hc2]; exact decSym_sym _ (by omega)
    have hlt0 : UInt8.ofNat (a.toNat / 4) < 64 := by
      rw [UInt8.lt_iff_toNat_lt]; simp [UInt8.toNat_ofNat]; omega
    have hlt1 : UInt8.ofNat (a.toNat % 4 * 16 + b.toNat / 16) < 64 := by
      rw [UInt8.lt_iff_toNat_lt]; simp [UInt8.toNat_ofNat]; omega
    have hlt2 : UInt8.ofNat (b.toNat % 16 * 4) < 64 := by
      rw [UInt8.lt_iff_toNat_lt]; simp [UInt8.toNat_ofNat]; omega
    have hnot_lor : ¬ ((UInt8.ofNat (a.toNat / 4) |||
                        UInt8.ofNat (a.toNat % 4 * 16 + b.toNat / 16) |||
                        UInt8.ofNat (b.toNat % 16 * 4) ||| 255) < 64) := by
      rw [lor4_lt_64_iff]
      rintro ⟨_, _, _, h255⟩
      exact absurd h255 (by decide)
    have hne10 : bs.get i (by omega) ≠ 10 := by
      rw [hc0]; exact sym_ne_10 _
    have hne61 : bs.get (i + 2) (by omega) ≠ 61 := by
      rw [hc2]; exact sym_ne_61 _
    have hand3 : (UInt8.ofNat (b.toNat % 16 * 4) &&& 3) = 0 := by
      apply UInt8.toNat_inj.mp
      rw [and_3_toNat]
      simp [UInt8.toNat_ofNat]
    have hpack0 : (UInt8.ofNat (a.toNat / 4) <<< 2) |||
                  (UInt8.ofNat (a.toNat % 4 * 16 + b.toNat / 16) >>> 4) = a := by
      apply UInt8.toNat_inj.mp
      rw [pack0_toNat hlt0 hlt1]
      simp [UInt8.toNat_ofNat]; omega
    have hpack1 : (UInt8.ofNat (a.toNat % 4 * 16 + b.toNat / 16) <<< 4) |||
                  (UInt8.ofNat (b.toNat % 16 * 4) >>> 2) = b := by
      apply UInt8.toNat_inj.mp
      rw [pack1_toNat hlt2]
      simp [UInt8.toNat_ofNat]; omega
    refine ⟨(out.push a).push b, by rw [byteArray_toList_push, byteArray_toList_push]; simp only [List.append_assoc, List.cons_append, List.nil_append], ?_⟩
    unfold parseLoop
    simp only [h4, ↓reduceDIte, decTable_uget, hv0, hv1, hv2, hc3, hc4, decSym_61,
               hnot_lor, ↓reduceIte, beq_iff_eq, hne10, hne61, hlt0, hlt1, hlt2, hand3,
               hpack0, hpack1, Bool.and_true, decide_true, beq_self_eq_true,
               Bench.Base64Line.encode, Bench.Base64Line.enc,
               List.length_append, List.length_cons, List.length_nil]
  | a :: b :: c :: suf' =>
    simp only [Bench.Base64Line.encode, Bench.Base64Line.enc, List.cons_append] at he
    obtain ⟨h0, hc0, he1⟩ := drop_head_get he
    obtain ⟨h1, hc1, he2⟩ := drop_head_get he1
    obtain ⟨h2, hc2, he3⟩ := drop_head_get he2
    obtain ⟨h3, hc3, he4⟩ := drop_head_get he3
    have h4 : i + 4 < bs.size := by
      have hlen := congrArg List.length he4
      simp [byteArray_toList_length] at hlen
      omega
    have ha := a.toNat_lt
    have hb := b.toNat_lt
    have hc := c.toNat_lt
    have hv0 : decSym (bs.get i (by omega)) = UInt8.ofNat (a.toNat / 4) := by
      rw [hc0]; exact decSym_sym _ (by omega)
    have hv1 : decSym (bs.get (i + 1) (by omega)) = UInt8.ofNat (a.toNat % 4 * 16 + b.toNat / 16) := by
      rw [hc1]; exact decSym_sym _ (by omega)
    have hv2 : decSym (bs.get (i + 2) (by omega)) = UInt8.ofNat (b.toNat % 16 * 4 + c.toNat / 64) := by
      rw [hc2]; exact decSym_sym _ (by omega)
    have hv3 : decSym (bs.get (i + 3) (by omega)) = UInt8.ofNat (c.toNat % 64) := by
      rw [hc3]; exact decSym_sym _ (by omega)
    have hlt0 : UInt8.ofNat (a.toNat / 4) < 64 := by
      rw [UInt8.lt_iff_toNat_lt]; simp [UInt8.toNat_ofNat]; omega
    have hlt1 : UInt8.ofNat (a.toNat % 4 * 16 + b.toNat / 16) < 64 := by
      rw [UInt8.lt_iff_toNat_lt]; simp [UInt8.toNat_ofNat]; omega
    have hlt2 : UInt8.ofNat (b.toNat % 16 * 4 + c.toNat / 64) < 64 := by
      rw [UInt8.lt_iff_toNat_lt]; simp [UInt8.toNat_ofNat]; omega
    have hlt3 : UInt8.ofNat (c.toNat % 64) < 64 := by
      rw [UInt8.lt_iff_toNat_lt]; simp [UInt8.toNat_ofNat]; omega
    have hlor : (UInt8.ofNat (a.toNat / 4) |||
                 UInt8.ofNat (a.toNat % 4 * 16 + b.toNat / 16) |||
                 UInt8.ofNat (b.toNat % 16 * 4 + c.toNat / 64) |||
                 UInt8.ofNat (c.toNat % 64)) < 64 :=
      (lor4_lt_64_iff _ _ _ _).mpr ⟨hlt0, hlt1, hlt2, hlt3⟩
    have hpack0 : (UInt8.ofNat (a.toNat / 4) <<< 2) |||
                  (UInt8.ofNat (a.toNat % 4 * 16 + b.toNat / 16) >>> 4) = a := by
      apply UInt8.toNat_inj.mp
      rw [pack0_toNat hlt0 hlt1]
      simp [UInt8.toNat_ofNat]; omega
    have hpack1 : (UInt8.ofNat (a.toNat % 4 * 16 + b.toNat / 16) <<< 4) |||
                  (UInt8.ofNat (b.toNat % 16 * 4 + c.toNat / 64) >>> 2) = b := by
      apply UInt8.toNat_inj.mp
      rw [pack1_toNat hlt2]
      simp [UInt8.toNat_ofNat]; omega
    have hpack2 : (UInt8.ofNat (b.toNat % 16 * 4 + c.toNat / 64) <<< 6) |||
                  UInt8.ofNat (c.toNat % 64) = c := by
      apply UInt8.toNat_inj.mp
      rw [pack2_toNat hlt3]
      simp [UInt8.toNat_ofNat]; omega
    have he4' : bs.toList.drop (i + 4) = Bench.Base64Line.encode suf' ++ rest := he4
    obtain ⟨v, hv, hrec⟩ := parseLoop_complete bs (i + 4) (((out.push a).push b).push c) suf' rest he4'
    refine ⟨v, ?_, ?_⟩
    · rw [hv, byteArray_toList_push, byteArray_toList_push, byteArray_toList_push]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    · unfold parseLoop
      simp only [h4, ↓reduceDIte, decTable_uget, hv0, hv1, hv2, hv3, hlor, ↓reduceIte,
                 hpack0, hpack1, hpack2]
      rw [hrec]
      simp only [Bench.Base64Line.encode, Bench.Base64Line.enc, List.cons_append,
                 List.length_cons]
      congr 2
      omega

theorem parse_complete {v : T} (bs : ByteArray) (rest : List UInt8) (hv : Valid v)
    (he : bs.toList = encode v ++ rest) : parse bs = some (v, (encode v).length) := by
  have _ := hv
  have he' : bs.toList.drop 0 = Bench.Base64Line.encode v.toList ++ rest := by
    simpa [encode] using he
  obtain ⟨v', hv', hp⟩ := parseLoop_complete bs 0 ByteArray.empty v.toList rest he'
  simp only [ByteArray.toList_empty, List.nil_append, Nat.zero_add] at hv' hp
  have hv_eq : v' = v := byteArray_ext_toList hv'
  subst hv_eq
  exact hp

end Submission.Base64Fast
