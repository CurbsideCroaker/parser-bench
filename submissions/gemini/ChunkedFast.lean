import Bench.Spec.ChunkedFast

namespace Submission.ChunkedFast
open Bench.ChunkedFast

/-! ## ByteArray helper lemmas -/

private theorem byteArray_get!_eq_getElem (bs : ByteArray) (i : Nat) (h : i < bs.size) :
    bs.get! i = bs[i] := by
  cases bs with
  | mk data =>
    change data[i]! = data[i]
    exact getElem!_pos data i h

private theorem byteArray_toList_loop_eq (bs : ByteArray) (i : Nat) (r : List UInt8) :
    ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
  rw [ByteArray.toList.loop.eq_1]
  split
  · rename_i h
    have hlt : bs.size - (i + 1) < bs.size - i := by omega
    rw [byteArray_toList_loop_eq bs (i + 1) (bs.get! i :: r)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    have hi : i < bs.data.toList.length := by
      simp only [Array.length_toList, ByteArray.size_data]
      exact h
    have hget : bs.get! i = bs.data.toList[i]'hi := by
      rw [byteArray_get!_eq_getElem bs i h, ByteArray.getElem_eq_getElem_data]
      exact (Array.getElem_toList (xs := bs.data) (i := i) (h := hi)).symm
    rw [hget]
    congr 1
    exact (List.drop_eq_getElem_cons hi).symm
  · rename_i h
    have hge : bs.data.toList.length ≤ i := by
      simp only [Array.length_toList, ByteArray.size_data]
      omega
    rw [List.drop_eq_nil_of_le hge, List.append_nil]
termination_by bs.size - i

private theorem byteArray_toList_eq (bs : ByteArray) : bs.toList = bs.data.toList := by
  unfold ByteArray.toList
  rw [byteArray_toList_loop_eq]
  simp

private theorem byteArray_length_toList (bs : ByteArray) : bs.toList.length = bs.size := by
  rw [byteArray_toList_eq]
  simp

private theorem byteArray_getElem_eq_toList (bs : ByteArray) (i : Nat) (h : i < bs.size) :
    bs[i] = bs.toList[i]'(by rw [byteArray_length_toList]; exact h) := by
  rw [ByteArray.getElem_eq_getElem_data]
  simp only [byteArray_toList_eq]
  exact (Array.getElem_toList (xs := bs.data) (i := i) (h := by simpa using h)).symm

private theorem byteArray_toList_extract (bs : ByteArray) (b e : Nat) :
    (bs.extract b e).toList = (bs.toList.drop b).take (e - b) := by
  rw [byteArray_toList_eq, ByteArray.data_extract, Array.toList_extract,
      List.extract_eq_take_drop, ← byteArray_toList_eq]

private theorem byteArray_ext_toList {a b : ByteArray} (h : a.toList = b.toList) : a = b := by
  apply ByteArray.ext
  rw [byteArray_toList_eq, byteArray_toList_eq] at h
  exact Array.toList_inj.mp h

/-! ## List slicing helper lemmas -/

private theorem drop_eq_cons_drop_succ {bs : ByteArray} {i : Nat} (h : i < bs.size) :
    bs.toList.drop i = bs[i] :: bs.toList.drop (i + 1) := by
  rw [byteArray_getElem_eq_toList bs i h]
  exact List.drop_eq_getElem_cons (by rw [byteArray_length_toList]; exact h)

private theorem drop_eq_take_append_drop {α : Type _} (l : List α) (i k : Nat) :
    l.drop i = (l.drop i).take k ++ l.drop (i + k) := by
  have h := List.take_append_drop k (l.drop i)
  rw [List.drop_drop] at h
  exact h.symm

private theorem eq_of_drop_eq_cons {bs : ByteArray} {pos : Nat} {b : UInt8} {rest : List UInt8}
    (h : bs.toList.drop pos = b :: rest) :
    ∃ hlt : pos < bs.size, bs[pos] = b ∧ bs.toList.drop (pos + 1) = rest := by
  have hlt : pos < bs.size := by
    cases Nat.lt_or_ge pos bs.size with
    | inl hlt => exact hlt
    | inr hge =>
      have hle : bs.toList.length ≤ pos := by rw [byteArray_length_toList]; omega
      rw [List.drop_eq_nil_of_le hle] at h
      cases h
  refine ⟨hlt, ?_, ?_⟩
  · rw [drop_eq_cons_drop_succ hlt] at h
    exact (List.cons.inj h).1
  · rw [drop_eq_cons_drop_succ hlt] at h
    exact (List.cons.inj h).2

/-! ## Hex digit and hex number helpers -/

@[inline]
private def hexDigitVal (b : UInt8) : Nat :=
  if 48 ≤ b ∧ b ≤ 57 then b.toNat - 48
  else if 97 ≤ b ∧ b ≤ 102 then b.toNat - 87
  else 16

private theorem hexDigit_hexDigitVal {b : UInt8} (h : hexDigitVal b < 16) :
    Bench.Chunked.hexDigit (hexDigitVal b) = b := by
  unfold hexDigitVal at h ⊢
  split at h
  · rename_i hb
    simp only [hb, and_self, ↓reduceIte]
    have h1 : 48 ≤ b.toNat := UInt8.le_iff_toNat_le.mp hb.1
    have h2 : b.toNat ≤ 57 := UInt8.le_iff_toNat_le.mp hb.2
    unfold Bench.Chunked.hexDigit
    have hlt : b.toNat - 48 < 10 := by omega
    simp only [hlt, ↓reduceIte]
    apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    change (48 + (b.toNat - 48)) % 256 = b.toNat
    have := b.toNat_lt
    omega
  · split at h
    · rename_i hnb hb
      simp only [hnb, ↓reduceIte, hb, and_self]
      have h1 : 97 ≤ b.toNat := UInt8.le_iff_toNat_le.mp hb.1
      have h2 : b.toNat ≤ 102 := UInt8.le_iff_toNat_le.mp hb.2
      unfold Bench.Chunked.hexDigit
      have hnlt : ¬ (b.toNat - 87 < 10) := by omega
      simp only [hnlt, ↓reduceIte]
      apply UInt8.eq_of_toBitVec_eq
      apply BitVec.eq_of_toNat_eq
      change (87 + (b.toNat - 87)) % 256 = b.toNat
      have := b.toNat_lt
      omega
    · omega

private theorem hexDigitVal_hexDigit {d : Nat} (hd : d < 16) :
    hexDigitVal (Bench.Chunked.hexDigit d) = d := by
  unfold Bench.Chunked.hexDigit hexDigitVal
  split
  · rename_i h10
    have hval : (UInt8.ofNat (48 + d)).toNat = 48 + d := by
      change (48 + d) % 256 = 48 + d; omega
    have h48 : (48 : UInt8).toNat = 48 := rfl
    have h57 : (57 : UInt8).toNat = 57 := rfl
    have hcond : 48 ≤ UInt8.ofNat (48 + d) ∧ UInt8.ofNat (48 + d) ≤ 57 := by
      constructor <;> rw [UInt8.le_iff_toNat_le, hval] <;> omega
    simp only [hcond, and_self, ↓reduceIte, hval]
    omega
  · rename_i h10
    have hval : (UInt8.ofNat (87 + d)).toNat = 87 + d := by
      change (87 + d) % 256 = 87 + d; omega
    have h57 : (57 : UInt8).toNat = 57 := rfl
    have h97 : (97 : UInt8).toNat = 97 := rfl
    have h102 : (102 : UInt8).toNat = 102 := rfl
    have hcond1 : ¬ (48 ≤ UInt8.ofNat (87 + d) ∧ UInt8.ofNat (87 + d) ≤ 57) := by
      intro ⟨_, hle⟩
      have : (UInt8.ofNat (87 + d)).toNat ≤ (57 : UInt8).toNat := UInt8.le_iff_toNat_le.mp hle
      omega
    have hcond2 : 97 ≤ UInt8.ofNat (87 + d) ∧ UInt8.ofNat (87 + d) ≤ 102 := by
      constructor <;> rw [UInt8.le_iff_toNat_le, hval] <;> omega
    simp only [hcond1, ↓reduceIte, hcond2, and_self, hval]
    omega

private theorem hexDigitVal_pos_of_ne_48 {b : UInt8} (hne : b ≠ 48) (hlt : hexDigitVal b < 16) :
    0 < hexDigitVal b := by
  cases Nat.eq_zero_or_pos (hexDigitVal b) with
  | inr hpos => exact hpos
  | inl heq =>
    have hb := hexDigit_hexDigitVal hlt
    rw [heq] at hb
    have h48 : Bench.Chunked.hexDigit 0 = 48 := rfl
    rw [h48] at hb
    exact absurd hb.symm hne

private theorem hexDigit_ne_48 {d : Nat} (hpos : 0 < d) (hlt : d < 16) :
    Bench.Chunked.hexDigit d ≠ 48 := by
  intro heq
  have := hexDigitVal_hexDigit hlt
  rw [heq] at this
  have h0 : hexDigitVal 48 = 0 := by decide
  omega

private theorem hexNum_step {acc d : Nat} (hpos : 0 < acc) (hd : d < 16) :
    Bench.Chunked.hexNum (acc * 16 + d) = Bench.Chunked.hexNum acc ++ [Bench.Chunked.hexDigit d] := by
  rw [Bench.Chunked.hexNum.eq_1]
  have hge : ¬ (acc * 16 + d < 16) := by omega
  simp only [hge, ↓reduceDIte]
  have hdiv : (acc * 16 + d) / 16 = acc := by omega
  have hmod : (acc * 16 + d) % 16 = d := by omega
  rw [hdiv, hmod]

private theorem hexNum_single {d : Nat} (hd : d < 16) :
    Bench.Chunked.hexNum d = [Bench.Chunked.hexDigit d] := by
  rw [Bench.Chunked.hexNum.eq_1]
  simp only [hd, ↓reduceDIte]

private def foldHex (acc : Nat) : List Nat → Nat
  | [] => acc
  | d :: ds => foldHex (acc * 16 + d) ds

private theorem foldHex_append (acc : Nat) (xs ys : List Nat) :
    foldHex acc (xs ++ ys) = foldHex (foldHex acc xs) ys := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, foldHex, ih]

private theorem foldHex_le (acc : Nat) (ds : List Nat) : acc ≤ foldHex acc ds := by
  induction ds generalizing acc with
  | nil => exact Nat.le_refl acc
  | cons d ds ih =>
    simp only [foldHex]
    have h1 : acc ≤ acc * 16 + d := by omega
    exact Nat.le_trans h1 (ih (acc * 16 + d))

private theorem hexNum_decomp {n : Nat} (hpos : 0 < n) :
    ∃ d0 ds, 0 < d0 ∧ d0 < 16 ∧ (∀ d ∈ ds, d < 16) ∧
      Bench.Chunked.hexNum n = Bench.Chunked.hexDigit d0 :: ds.map Bench.Chunked.hexDigit ∧
      foldHex d0 ds = n := by
  by_cases h16 : n < 16
  · refine ⟨n, [], hpos, h16, by simp, ?_, rfl⟩
    rw [hexNum_single h16]
    rfl
  · have hdiv_pos : 0 < n / 16 := by omega
    have hdiv_lt : n / 16 < n := Nat.div_lt_self (by omega) (by decide)
    obtain ⟨d0, ds, hd0_pos, hd0_lt, hds, hhex, hfold⟩ := hexNum_decomp hdiv_pos
    refine ⟨d0, ds ++ [n % 16], hd0_pos, hd0_lt, ?_, ?_, ?_⟩
    · intro d hd
      rw [List.mem_append] at hd
      cases hd with
      | inl h => exact hds d h
      | inr h =>
        simp only [List.mem_singleton] at h
        omega
    · rw [Bench.Chunked.hexNum.eq_1]
      simp only [h16, ↓reduceDIte, hhex, List.map_append, List.map_cons, List.map_nil,
        List.cons_append]
    · rw [foldHex_append, hfold]
      simp only [foldHex]
      omega
termination_by n

/-! ## Core parser implementation -/

private def parseHexRest (bs : ByteArray) (pos : Nat) (acc : Nat) : Option (Nat × Nat) :=
  if h : pos < bs.size then
    let d := hexDigitVal bs[pos]
    if d < 16 then
      let acc' := acc * 16 + d
      if acc' < 2 ^ 32 then
        parseHexRest bs (pos + 1) acc'
      else
        none
    else
      some (acc, pos)
  else
    some (acc, pos)
termination_by bs.size - pos

private theorem parseHexRest_pos_le {bs : ByteArray} {pos acc val endPos : Nat}
    (h : parseHexRest bs pos acc = some (val, endPos)) : pos ≤ endPos := by
  unfold parseHexRest at h
  split at h
  · dsimp +zetaHave only at h
    split at h
    · split at h
      · have ih := parseHexRest_pos_le h
        omega
      · cases h
    · cases h
      exact Nat.le_refl _
  · cases h
    exact Nat.le_refl _
termination_by bs.size - pos

private theorem parseHexRest_sound {bs : ByteArray} {pos acc val endPos : Nat}
    (hpos : 0 < acc) (hacc : acc < 2 ^ 32)
    (h : parseHexRest bs pos acc = some (val, endPos)) :
    pos ≤ endPos ∧ 0 < val ∧ val < 2 ^ 32 ∧
      Bench.Chunked.hexNum acc ++ bs.toList.drop pos =
        Bench.Chunked.hexNum val ++ bs.toList.drop endPos := by
  unfold parseHexRest at h
  split at h
  · rename_i hlt
    dsimp +zetaHave only at h
    split at h
    · rename_i hd
      split at h
      · rename_i hacc'
        have hpos' : 0 < acc * 16 + hexDigitVal bs[pos] := by omega
        obtain ⟨hle, hval_pos, hval_lt, heq⟩ := parseHexRest_sound hpos' hacc' h
        refine ⟨by omega, hval_pos, hval_lt, ?_⟩
        rw [drop_eq_cons_drop_succ hlt]
        rw [← hexDigit_hexDigitVal hd]
        rw [← List.singleton_append, ← List.append_assoc]
        have hstep := hexNum_step hpos hd
        rw [← hstep]
        exact heq
      · cases h
    · cases h
      exact ⟨Nat.le_refl _, hpos, hacc, rfl⟩
  · cases h
    exact ⟨Nat.le_refl _, hpos, hacc, rfl⟩
termination_by bs.size - pos

private theorem parseHexRest_complete (bs : ByteArray) (pos acc : Nat)
    (ds : List Nat) (rest : List UInt8)
    (hds : ∀ d ∈ ds, d < 16)
    (hlt : foldHex acc ds < 2 ^ 32)
    (hrest : ∀ b rest', rest = b :: rest' → hexDigitVal b = 16)
    (he : bs.toList.drop pos = ds.map Bench.Chunked.hexDigit ++ rest) :
    parseHexRest bs pos acc = some (foldHex acc ds, pos + ds.length) := by
  induction ds generalizing pos acc with
  | nil =>
    simp only [List.map_nil, List.nil_append, List.length_nil, Nat.add_zero, foldHex] at he ⊢
    unfold parseHexRest
    split
    · rename_i hpos
      rw [drop_eq_cons_drop_succ hpos] at he
      have h16 := hrest bs[pos] (bs.toList.drop (pos + 1)) he.symm
      have hnot : ¬ (hexDigitVal bs[pos] < 16) := by omega
      simp only [hnot, ↓reduceIte]
    · rfl
  | cons d ds ih =>
    simp only [List.map_cons, List.cons_append] at he
    obtain ⟨hpos, hb, hdrop⟩ := eq_of_drop_eq_cons he
    have hd : d < 16 := hds d (List.mem_cons_self ..)
    have hds' : ∀ x ∈ ds, x < 16 := fun x hx => hds x (List.mem_cons_of_mem d hx)
    have hacc'_lt : acc * 16 + d < 2 ^ 32 := by
      have := foldHex_le (acc * 16 + d) ds
      simp only [foldHex] at hlt
      omega
    unfold parseHexRest
    simp only [hpos, ↓reduceDIte, hb, hexDigitVal_hexDigit hd, hd, ↓reduceIte, hacc'_lt]
    rw [ih (pos + 1) (acc * 16 + d) hds' hlt hdrop]
    simp only [foldHex, List.length_cons]
    congr 2
    omega

private def parseChunks (bs : ByteArray) (pos : Nat) (acc : List ByteArray) :
    Option (List ByteArray × Nat) :=
  if h0 : pos < bs.size then
    let b0 := bs[pos]
    if b0 == 48 then
      if h4 : pos + 5 ≤ bs.size then
        if bs[pos + 1] == 13 && bs[pos + 2] == 10 && bs[pos + 3] == 13 && bs[pos + 4] == 10 then
          some (acc.reverse, pos + 5)
        else
          none
      else
        none
    else
      let d0 := hexDigitVal b0
      if d0 < 16 then
        match hhex : parseHexRest bs (pos + 1) d0 with
        | none => none
        | some (len, pos1) =>
          if h1 : pos1 + 2 ≤ bs.size then
            if bs[pos1] == 13 && bs[pos1 + 1] == 10 then
              let dataStart := pos1 + 2
              let dataEnd := dataStart + len
              if h2 : dataEnd + 2 ≤ bs.size then
                if bs[dataEnd] == 13 && bs[dataEnd + 1] == 10 then
                  let chunk := bs.extract dataStart dataEnd
                  have hlt : pos < dataEnd + 2 := by
                    have := parseHexRest_pos_le hhex
                    omega
                  parseChunks bs (dataEnd + 2) (chunk :: acc)
                else
                  none
              else
                none
            else
              none
          else
            none
      else
        none
  else
    none
termination_by bs.size - pos

def parse : ByteArray → Option (T × Nat) :=
  fun bs => parseChunks bs 0 []

/-! ## Soundness and completeness proofs -/

private theorem encode_nil : encode ([] : T) = [48, 13, 10, 13, 10] := rfl

private theorem encode_cons (c : ByteArray) (cs : T) :
    encode (c :: cs) =
      Bench.Chunked.hexNum c.toList.length ++ Bench.Chunked.crlf ++ c.toList ++
        Bench.Chunked.crlf ++ encode cs := by
  simp only [encode, Bench.Chunked.encode, Bench.Chunked.encodeChunks, List.map_cons,
    List.append_assoc]

private theorem valid_nil : Valid ([] : T) := by
  intro c hc
  simp at hc

private theorem valid_cons_iff (c : ByteArray) (cs : T) :
    Valid (c :: cs) ↔ (0 < c.toList.length ∧ c.toList.length < 2 ^ 32) ∧ Valid cs := by
  simp only [Valid, Bench.Chunked.Valid, List.map_cons, List.mem_cons, forall_eq_or_imp]

private theorem parseChunks_sound {bs : ByteArray} {pos : Nat} {acc v : List ByteArray} {n : Nat}
    (h : parseChunks bs pos acc = some (v, n)) :
    ∃ tail, v = acc.reverse ++ tail ∧ Valid tail ∧
      bs.toList.drop pos = encode tail ++ bs.toList.drop n := by
  unfold parseChunks at h
  split at h
  · rename_i h0
    dsimp only at h
    split at h
    · rename_i hb0
      split at h
      · rename_i h4
        split at h
        · rename_i hbytes
          cases h
          refine ⟨[], by simp, valid_nil, ?_⟩
          simp only [Bool.and_eq_true, beq_iff_eq] at hb0 hbytes
          obtain ⟨⟨⟨hb1, hb2⟩, hb3⟩, hb4⟩ := hbytes
          rw [encode_nil]
          rw [drop_eq_cons_drop_succ (by omega : pos < bs.size)]
          rw [drop_eq_cons_drop_succ (by omega : pos + 1 < bs.size)]
          rw [drop_eq_cons_drop_succ (by omega : pos + 2 < bs.size)]
          rw [drop_eq_cons_drop_succ (by omega : pos + 3 < bs.size)]
          rw [drop_eq_cons_drop_succ (by omega : pos + 4 < bs.size)]
          rw [hb0, hb1, hb2, hb3, hb4]
          rfl
        · cases h
      · cases h
    · rename_i hb0
      split at h
      · rename_i hd0
        cases hhex : parseHexRest bs (pos + 1) (hexDigitVal bs[pos]) with
        | none => rw [hhex] at h; cases h
        | some res =>
          rcases res with ⟨len, pos1⟩
          rw [hhex] at h
          dsimp +zetaHave only at h
          split at h
          · rename_i h1
            split at h
            · rename_i hcrlf1
              split at h
              · rename_i h2
                split at h
                · rename_i hcrlf2
                  have hne48 : bs[pos] ≠ 48 := by
                    intro heq; apply hb0; simp [heq]
                  have hd0_pos : 0 < hexDigitVal bs[pos] :=
                    hexDigitVal_pos_of_ne_48 hne48 hd0
                  have hd0_lt2 : hexDigitVal bs[pos] < 2 ^ 32 := by omega
                  obtain ⟨hle, hlen_pos, hlen_lt, hhex_eq⟩ :=
                    parseHexRest_sound hd0_pos hd0_lt2 hhex
                  have hterm : bs.size - (pos1 + 2 + len + 2) < bs.size - pos := by omega
                  obtain ⟨tail', hv_eq, hvalid', hdrop_tail⟩ := parseChunks_sound h
                  let chunk := bs.extract (pos1 + 2) (pos1 + 2 + len)
                  have hchunk_toList : chunk.toList = (bs.toList.drop (pos1 + 2)).take len := by
                    dsimp only [chunk]
                    rw [byteArray_toList_extract]
                    congr 1
                    omega
                  have hchunk_len : chunk.toList.length = len := by
                    rw [byteArray_length_toList]
                    dsimp only [chunk]
                    rw [ByteArray.size_extract]
                    omega
                  refine ⟨chunk :: tail', ?_, ?_, ?_⟩
                  · rw [hv_eq]
                    simp [chunk]
                  · rw [valid_cons_iff]
                    exact ⟨⟨by omega, by omega⟩, hvalid'⟩
                  · simp only [Bool.and_eq_true, beq_iff_eq] at hcrlf1 hcrlf2
                    rw [encode_cons, hchunk_len]
                    have hdrop_pos : bs.toList.drop pos =
                        Bench.Chunked.hexNum len ++ bs.toList.drop pos1 := by
                      rw [drop_eq_cons_drop_succ h0]
                      rw [← hexDigit_hexDigitVal hd0]
                      have hsingle := hexNum_single hd0
                      rw [← List.singleton_append, ← hsingle]
                      exact hhex_eq
                    have hdrop_pos1 : bs.toList.drop pos1 =
                        Bench.Chunked.crlf ++ bs.toList.drop (pos1 + 2) := by
                      rw [drop_eq_cons_drop_succ (by omega : pos1 < bs.size)]
                      rw [drop_eq_cons_drop_succ (by omega : pos1 + 1 < bs.size)]
                      rw [hcrlf1.1, hcrlf1.2]
                      rfl
                    have hdrop_data : bs.toList.drop (pos1 + 2) =
                        chunk.toList ++ bs.toList.drop (pos1 + 2 + len) := by
                      rw [hchunk_toList]
                      exact drop_eq_take_append_drop bs.toList (pos1 + 2) len
                    have hdrop_end : bs.toList.drop (pos1 + 2 + len) =
                        Bench.Chunked.crlf ++ bs.toList.drop (pos1 + 2 + len + 2) := by
                      rw [drop_eq_cons_drop_succ (by omega : pos1 + 2 + len < bs.size)]
                      rw [drop_eq_cons_drop_succ (by omega : pos1 + 2 + len + 1 < bs.size)]
                      rw [hcrlf2.1, hcrlf2.2]
                      rfl
                    rw [hdrop_pos, hdrop_pos1, hdrop_data, hdrop_end, hdrop_tail]
                    simp only [List.append_assoc]
                · cases h
              · cases h
            · cases h
          · cases h
      · cases h
  · cases h
termination_by bs.size - pos

private theorem parseChunks_complete (bs : ByteArray) (pos : Nat) (acc tail : List ByteArray)
    (rest : List UInt8) (hv : Valid tail)
    (he : bs.toList.drop pos = encode tail ++ rest) :
    parseChunks bs pos acc = some (acc.reverse ++ tail, pos + (encode tail).length) := by
  induction tail generalizing pos acc with
  | nil =>
    rw [encode_nil] at he ⊢
    simp only [List.cons_append, List.nil_append] at he
    obtain ⟨h0, hb0, he1⟩ := eq_of_drop_eq_cons he
    obtain ⟨h1, hb1, he2⟩ := eq_of_drop_eq_cons he1
    obtain ⟨h2, hb2, he3⟩ := eq_of_drop_eq_cons he2
    obtain ⟨h3, hb3, he4⟩ := eq_of_drop_eq_cons he3
    obtain ⟨h4, hb4, _⟩ := eq_of_drop_eq_cons he4
    unfold parseChunks
    simp only [h0, ↓reduceDIte, hb0, beq_self_eq_true, ↓reduceIte]
    have hle5 : pos + 5 ≤ bs.size := by omega
    simp only [hle5, ↓reduceDIte, hb1, hb2, hb3, hb4, beq_self_eq_true, Bool.and_self, ↓reduceIte,
      List.append_nil, List.length_cons, List.length_nil]
  | cons c cs ih =>
    rw [valid_cons_iff] at hv
    obtain ⟨⟨hc_pos, hc_lt⟩, hcs_valid⟩ := hv
    rw [encode_cons] at he ⊢
    obtain ⟨d0, ds, hd0_pos, hd0_lt, hds_lt, hhex_eq, hfold_eq⟩ := hexNum_decomp hc_pos
    have he' : bs.toList.drop pos =
        Bench.Chunked.hexDigit d0 ::
          (ds.map Bench.Chunked.hexDigit ++
            (Bench.Chunked.crlf ++ c.toList ++ Bench.Chunked.crlf ++ encode cs ++ rest)) := by
      rw [he, hhex_eq]
      simp only [List.append_assoc, List.cons_append]
    obtain ⟨h0, hb0, hdrop1⟩ := eq_of_drop_eq_cons he'
    have hne48 : (bs[pos] == 48) = false := by
      rw [hb0]
      exact beq_false_of_ne (hexDigit_ne_48 hd0_pos hd0_lt)
    have hd0_val : hexDigitVal bs[pos] = d0 := by
      rw [hb0, hexDigitVal_hexDigit hd0_lt]
    have hrest13 : ∀ b rest',
        Bench.Chunked.crlf ++ c.toList ++ Bench.Chunked.crlf ++ encode cs ++ rest = b :: rest' →
        hexDigitVal b = 16 := by
      intro b rest' hreq
      simp only [Bench.Chunked.crlf, List.cons_append, List.nil_append] at hreq
      have hb13 : b = 13 := (List.cons.inj hreq).1.symm
      rw [hb13]
      decide
    have hhex_res : parseHexRest bs (pos + 1) d0 =
        some (c.toList.length, pos + 1 + ds.length) := by
      have := parseHexRest_complete bs (pos + 1) d0 ds
        (Bench.Chunked.crlf ++ c.toList ++ Bench.Chunked.crlf ++ encode cs ++ rest)
        hds_lt (by rw [hfold_eq]; exact hc_lt) hrest13 hdrop1
      rw [hfold_eq] at this
      exact this
    let pos1 := pos + 1 + ds.length
    have hhex_len : (Bench.Chunked.hexNum c.toList.length).length = 1 + ds.length := by
      rw [hhex_eq]
      simp
      omega
    have hdrop_pos1 : bs.toList.drop pos1 =
        Bench.Chunked.crlf ++ c.toList ++ Bench.Chunked.crlf ++ encode cs ++ rest := by
      have h := congrArg (List.drop ds.length) hdrop1
      have hnil : (ds.map Bench.Chunked.hexDigit).drop ds.length = [] :=
        List.drop_eq_nil_of_le (by simp)
      rw [List.drop_drop, List.drop_append_of_le_length (by simp), hnil, List.nil_append] at h
      exact h
    simp only [Bench.Chunked.crlf, List.cons_append, List.nil_append] at hdrop_pos1
    obtain ⟨h1a, hb1a, hdrop_pos1_1⟩ := eq_of_drop_eq_cons hdrop_pos1
    obtain ⟨h1b, hb1b, hdrop_data⟩ := eq_of_drop_eq_cons hdrop_pos1_1
    have h1 : pos1 + 2 ≤ bs.size := by omega
    have hdrop_data' : bs.toList.drop (pos1 + 2) =
        c.toList ++ [13, 10] ++ encode cs ++ rest := by
      simpa only [Nat.add_assoc] using hdrop_data
    have hdrop_end : bs.toList.drop (pos1 + 2 + c.toList.length) =
        13 :: 10 :: (encode cs ++ rest) := by
      have h := congrArg (List.drop c.toList.length) hdrop_data'
      rw [List.drop_drop] at h
      simp only [List.append_assoc] at h
      rw [List.drop_append_of_le_length (Nat.le_refl _), List.drop_length, List.nil_append] at h
      exact h
    obtain ⟨h2a, hb2a, hdrop_end_1⟩ := eq_of_drop_eq_cons hdrop_end
    obtain ⟨h2b, hb2b, hdrop_next⟩ := eq_of_drop_eq_cons hdrop_end_1
    have h2 : pos1 + 2 + c.toList.length + 2 ≤ bs.size := by omega
    have hdrop_next' : bs.toList.drop (pos1 + 2 + c.toList.length + 2) = encode cs ++ rest := by
      simpa only [Nat.add_assoc] using hdrop_next
    have hchunk_eq : bs.extract (pos1 + 2) (pos1 + 2 + c.toList.length) = c := by
      apply byteArray_ext_toList
      rw [byteArray_toList_extract]
      have hsub : pos1 + 2 + c.toList.length - (pos1 + 2) = c.toList.length := by omega
      rw [hsub, hdrop_data']
      simp only [List.append_assoc]
      rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
    have hhex_res' : parseHexRest bs (pos + 1) (hexDigitVal bs[pos]) =
        some (c.toList.length, pos1) := by
      rw [hd0_val]
      exact hhex_res
    unfold parseChunks
    simp only [h0, ↓reduceDIte, hne48, Bool.false_eq_true, ↓reduceIte, hd0_val, hd0_lt]
    split
    · rename_i hnone
      rw [hhex_res'] at hnone
      cases hnone
    · rename_i len' pos1' hsome
      rw [hhex_res'] at hsome
      cases hsome
      simp only [h1, ↓reduceDIte, hb1a, hb1b, beq_self_eq_true, Bool.and_self, ↓reduceIte,
        h2, hb2a, hb2b]
      rw [hchunk_eq]
      rw [ih (pos1 + 2 + c.toList.length + 2) (c :: acc) hcs_valid hdrop_next']
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append,
        List.length_append, Bench.Chunked.crlf, List.length_cons, List.length_nil]
      congr 2
      omega

theorem parse_sound {bs : ByteArray} {v : T} {n : Nat}
    (h : parse bs = some (v, n)) : Valid v ∧ bs.toList = encode v ++ bs.toList.drop n := by
  obtain ⟨tail, hv, hvalid, hdrop⟩ := parseChunks_sound h
  simp only [List.reverse_nil, List.nil_append, List.drop_zero] at hv hdrop
  subst hv
  exact ⟨hvalid, hdrop⟩

theorem parse_complete {v : T} (bs : ByteArray) (rest : List UInt8) (hv : Valid v)
    (he : bs.toList = encode v ++ rest) : parse bs = some (v, (encode v).length) := by
  unfold parse
  have h := parseChunks_complete bs 0 [] v rest hv (by simpa using he)
  simpa using h

end Submission.ChunkedFast
