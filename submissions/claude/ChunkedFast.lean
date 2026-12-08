import Bench.Spec.ChunkedFast

namespace Submission.ChunkedFast
open Bench.ChunkedFast
open Bench.Chunked (hexDigit hexNum crlf encodeChunks)

def isHex (b : UInt8) : Bool := (48 ≤ b && b ≤ 57) || (97 ≤ b && b ≤ 102)
def dv (b : UInt8) : Nat := if b ≤ 57 then b.toNat - 48 else b.toNat - 87

theorem isHex_iff (b : UInt8) : isHex b = true ↔
    (48 ≤ b.toNat ∧ b.toNat ≤ 57) ∨ (97 ≤ b.toNat ∧ b.toNat ≤ 102) := by
  simp [isHex, UInt8.le_iff_toNat_le]

theorem dv_eq (b : UInt8) : dv b = if b.toNat ≤ 57 then b.toNat - 48 else b.toNat - 87 := by
  simp [dv, UInt8.le_iff_toNat_le]

theorem hexDigit_toNat (d : Nat) (h : d < 16) :
    (hexDigit d).toNat = if d < 10 then 48 + d else 87 + d := by
  unfold hexDigit
  split <;> simp [UInt8.toNat_ofNat] <;> omega

theorem hexDigit_isHex (d : Nat) (h : d < 16) : isHex (hexDigit d) = true := by
  rw [isHex_iff, hexDigit_toNat d h]; split <;> omega

theorem dv_hexDigit (d : Nat) (h : d < 16) : dv (hexDigit d) = d := by
  rw [dv_eq, hexDigit_toNat d h]; split <;> split <;> omega

theorem hexDigit_ne_zero (d : Nat) (h : d < 16) (h0 : d ≠ 0) : hexDigit d ≠ 48 := by
  intro he
  have := congrArg UInt8.toNat he
  rw [hexDigit_toNat d h] at this
  simp at this; split at this <;> omega

theorem dv_lt (b : UInt8) (h : isHex b = true) : dv b < 16 := by
  rw [isHex_iff] at h; rw [dv_eq]; split <;> omega

theorem dv_pos (b : UInt8) (h : isHex b = true) (h0 : b ≠ 48) : 0 < dv b := by
  have h0' : b.toNat ≠ 48 := fun e => h0 (UInt8.toNat_inj.mp (by simpa using e))
  rw [isHex_iff] at h; rw [dv_eq]; split <;> omega

theorem hexDigit_dv (b : UInt8) (h : isHex b = true) : hexDigit (dv b) = b := by
  apply UInt8.toNat_inj.mp
  rw [hexDigit_toNat _ (dv_lt b h)]
  rw [isHex_iff] at h; rw [dv_eq]; split <;> split <;> omega

theorem hexNum_lt (n : Nat) (h : n < 16) : hexNum n = [hexDigit n] := by
  rw [hexNum]; simp [h]

theorem hexNum_step (a d : Nat) (ha : 1 ≤ a) (hd : d < 16) :
    hexNum (a * 16 + d) = hexNum a ++ [hexDigit d] := by
  rw [hexNum, dif_neg (by omega)]
  have h1 : (a * 16 + d) / 16 = a := by omega
  have h2 : (a * 16 + d) % 16 = d := by omega
  rw [h1, h2]

def step (acc : Nat) (b : UInt8) : Nat := acc * 16 + dv b

theorem hexNum_val (n : Nat) : (hexNum n).foldl step 0 = n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [hexNum]
    split
    · simp [step, dv_hexDigit n (by omega)]
    · rw [List.foldl_append, ih (n / 16) (by omega)]
      simp [step, dv_hexDigit (n % 16) (by omega)]
      omega

theorem hexNum_allHex (n : Nat) : ∀ x ∈ hexNum n, isHex x = true := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [hexNum]
    split
    · simp [hexDigit_isHex n (by omega)]
    · intro x hx
      simp at hx
      rcases hx with hx | hx
      · exact ih (n / 16) (by omega) x hx
      · subst hx; exact hexDigit_isHex _ (by omega)

theorem hexNum_head (n : Nat) (h : 1 ≤ n) : ∃ x t, hexNum n = x :: t ∧ x ≠ 48 := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [hexNum]
    split
    · exact ⟨_, _, rfl, hexDigit_ne_zero n (by omega) (by omega)⟩
    · obtain ⟨x, t, he, hx⟩ := ih (n / 16) (by omega) (by omega)
      exact ⟨x, t ++ _, by rw [he]; rfl, hx⟩

theorem foldl_step_ge (ds : List UInt8) (acc : Nat) : acc ≤ ds.foldl step acc := by
  induction ds generalizing acc with
  | nil => simp
  | cons x ds ih => simp only [List.foldl]; have := ih (step acc x); simp [step] at *; omega

/-! ByteArray basics -/

theorem toList_eq (bs : ByteArray) : bs.toList = bs.data.toList := by
  have key : ∀ k i r, bs.size - i = k →
      ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
    intro k
    induction k with
    | zero =>
      intro i r hk
      rw [ByteArray.toList.loop.eq_1, ite_eq_right (by intro h; omega)]
      have : bs.data.toList.length ≤ i := by rw [Array.length_toList, ByteArray.size_data]; omega
      rw [List.drop_eq_nil_of_le this, List.append_nil]
    | succ k ih =>
      intro i r hk
      have hi' : i < bs.size := by omega
      rw [ByteArray.toList.loop.eq_1, if_pos hi', ih (i + 1) _ (by omega)]
      have hi : i < bs.data.toList.length := by rw [Array.length_toList, ByteArray.size_data]; omega
      rw [List.drop_eq_getElem_cons hi]
      have hg : bs.get! i = bs.data.toList[i] := by
        cases bs with
        | mk d =>
          simp only [ByteArray.get!, Array.getElem_toList]
          exact getElem!_pos d i _
      rw [hg]; simp
  have := key _ 0 [] rfl
  simpa [ByteArray.toList] using this

theorem getElem_eq (bs : ByteArray) (i : Nat) (h : i < bs.size) :
    bs[i] = bs.data.toList[i]'(by rw [Array.length_toList, ByteArray.size_data]; exact h) := by
  rw [ByteArray.getElem_eq_getElem_data, Array.getElem_toList]

theorem length_eq (bs : ByteArray) : bs.data.toList.length = bs.size := by
  rw [Array.length_toList, ByteArray.size_data]

theorem drop_of_getElem (bs : ByteArray) (i : Nat) (h : i < bs.size) :
    bs.data.toList.drop i = bs[i] :: bs.data.toList.drop (i + 1) := by
  rw [getElem_eq, List.drop_eq_getElem_cons]

theorem getElem_of_drop (bs : ByteArray) (i : Nat) (b : UInt8) (r : List UInt8)
    (h : bs.data.toList.drop i = b :: r) :
    ∃ hi : i < bs.size, bs[i] = b ∧ bs.data.toList.drop (i + 1) = r := by
  have hi : i < bs.size := by
    rw [← length_eq]
    false_or_by_contra
    rw [List.drop_eq_nil_of_le (by omega)] at h
    cases h
  refine ⟨hi, ?_⟩
  rw [drop_of_getElem bs i hi] at h
  injection h with h1 h2
  exact ⟨h1, h2⟩

/-! The parser -/

def hexLoop (bs : ByteArray) (i acc : Nat) : Nat × Nat :=
  if h : i < bs.size then
    if isHex bs[i] && acc < 4294967296 then hexLoop bs (i + 1) (acc * 16 + dv bs[i]) else (acc, i)
  else (acc, i)
termination_by bs.size - i

@[inline] def at? (bs : ByteArray) (i : Nat) (b : UInt8) : Bool :=
  if h : i < bs.size then bs[i] == b else false

theorem hexLoop_ge (bs : ByteArray) (i acc : Nat) : i ≤ (hexLoop bs i acc).2 := by
  rw [hexLoop]
  split
  · split
    · have := hexLoop_ge bs (i + 1) (acc * 16 + dv bs[i])
      omega
    · simp
  · simp
termination_by bs.size - i

theorem hexLoop_sound (bs : ByteArray) (i acc : Nat) (ha : 1 ≤ acc) :
    hexNum acc ++ bs.data.toList.drop i =
      hexNum (hexLoop bs i acc).1 ++ bs.data.toList.drop (hexLoop bs i acc).2 := by
  rw [hexLoop]
  split
  · rename_i hi
    split
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      rw [← hexLoop_sound bs (i + 1) _ (by omega), hexNum_step _ _ ha (dv_lt _ hc.1),
        hexDigit_dv _ hc.1, drop_of_getElem bs i hi]
      simp
    · simp
  · simp
termination_by bs.size - i

theorem hexLoop_complete (bs : ByteArray) (b : UInt8) (r : List UInt8) (hb : isHex b = false)
    (ds : List UInt8) (hds : ∀ x ∈ ds, isHex x = true) (i acc : Nat)
    (hl : bs.data.toList.drop i = ds ++ b :: r) (hf : ds.foldl step acc < 4294967296) :
    hexLoop bs i acc = (ds.foldl step acc, i + ds.length) := by
  induction ds generalizing i acc with
  | nil =>
    obtain ⟨hi, hbi, -⟩ := getElem_of_drop bs i b r hl
    rw [hexLoop, dif_pos hi]
    simp [hbi, hb]
  | cons x ds ih =>
    obtain ⟨hi, hxi, hr⟩ := getElem_of_drop bs i x _ hl
    have hx := hds x (by simp)
    have hge := foldl_step_ge ds (step acc x)
    simp only [List.foldl] at hf
    have hs : acc ≤ step acc x := by unfold step; omega
    have hacc : acc < 4294967296 := by omega
    rw [hexLoop, dif_pos hi]
    simp only [hxi, hx, hacc, decide_true, Bool.and_self, if_true]
    rw [show acc * 16 + dv x = step acc x from rfl,
      ih (fun y hy => hds y (by simp [hy])) (i + 1) _ hr hf]
    simp; omega

theorem at?_lt {bs : ByteArray} {k : Nat} {b : UInt8} (h : at? bs k b = true) : k < bs.size := by
  unfold at? at h
  split at h
  · assumption
  · cases h

theorem at?_drop {bs : ByteArray} {k : Nat} {b : UInt8} (h : at? bs k b = true) :
    bs.data.toList.drop k = b :: bs.data.toList.drop (k + 1) := by
  unfold at? at h
  split at h
  · rename_i hk
    rw [drop_of_getElem bs k hk]
    simp at h
    rw [h]
  · cases h

theorem at?_of_drop {bs : ByteArray} {k : Nat} {b : UInt8} {r : List UInt8}
    (h : bs.data.toList.drop k = b :: r) : at? bs k b = true := by
  obtain ⟨hk, hb, -⟩ := getElem_of_drop bs k b r h
  simp [at?, hk, hb]

def go (bs : ByteArray) (i : Nat) (acc : Array ByteArray) : Option (T × Nat) :=
  if h : i < bs.size then
    if bs[i] = 48 then
      if at? bs (i + 1) 13 && at? bs (i + 2) 10 && at? bs (i + 3) 13 && at? bs (i + 4) 10 then
        some (acc.toList, i + 5)
      else none
    else if isHex bs[i] then
      let r := hexLoop bs (i + 1) (dv bs[i])
      if hc : 0 < r.1 ∧ r.1 < 4294967296 ∧ at? bs r.2 13 = true ∧ at? bs (r.2 + 1) 10 = true ∧
          at? bs (r.2 + 2 + r.1) 13 = true ∧ at? bs (r.2 + 3 + r.1) 10 = true then
        go bs (r.2 + 4 + r.1) (acc.push (bs.extract (r.2 + 2) (r.2 + 2 + r.1)))
      else none
    else none
  else none
termination_by bs.size - i
decreasing_by
  have h1 := hexLoop_ge bs (i + 1) (dv bs[i])
  have _h2 := at?_lt hc.2.2.2.2.2
  omega

def parse (bs : ByteArray) : Option (T × Nat) := go bs 0 #[]

/-! Proofs -/

theorem encode_nil : encode [] = [48, 13, 10, 13, 10] := rfl

theorem encode_cons (c : ByteArray) (v : T) :
    encode (c :: v) = hexNum c.toList.length ++ 13 :: 10 :: (c.toList ++ 13 :: 10 :: encode v) := by
  simp [encode, Bench.Chunked.encode, encodeChunks, crlf]

theorem valid_nil : Valid [] := by simp [Valid, Bench.Chunked.Valid]

theorem valid_cons (c : ByteArray) (v : T) :
    Valid (c :: v) ↔ (0 < c.toList.length ∧ c.toList.length < 2 ^ 32) ∧ Valid v := by
  simp [Valid, Bench.Chunked.Valid]

theorem extract_toList (bs : ByteArray) (a b : Nat) :
    (bs.extract a b).toList = (bs.data.toList.drop a).take (b - a) := by
  rw [toList_eq, ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]

theorem go_sound (bs : ByteArray) (i : Nat) (acc : Array ByteArray) (w : T) (m : Nat)
    (h : go bs i acc = some (w, m)) :
    ∃ v, w = acc.toList ++ v ∧ Valid v ∧
      bs.data.toList.drop i = encode v ++ bs.data.toList.drop m := by
  rw [go] at h
  split at h
  · rename_i hi
    split at h
    · rename_i h48
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨[], by simp, valid_nil, ?_⟩
        rw [drop_of_getElem bs i hi, h48, at?_drop c1, at?_drop c2, at?_drop c3, at?_drop c4]
        rfl
      · cases h
    · rename_i h48
      split at h
      · rename_i hx
        have hd := dv_pos _ hx h48
        have hs := hexLoop_sound bs (i + 1) (dv bs[i]) hd
        rw [hexNum_lt _ (dv_lt _ hx), hexDigit_dv _ hx, List.singleton_append,
          ← drop_of_getElem bs i hi] at hs
        have hge := hexLoop_ge bs (i + 1) (dv bs[i])
        generalize hexLoop bs (i + 1) (dv bs[i]) = r at h hs hge
        obtain ⟨n, j⟩ := r
        simp only at h hs hge
        split at h
        · rename_i hc
          obtain ⟨c0, c1, c2, c3, c4, c5⟩ := hc
          have hlt := at?_lt c5
          obtain ⟨v, rfl, hv, hd'⟩ := go_sound bs _ _ w m h
          let c := bs.extract (j + 2) (j + 2 + n)
          have hcl : c.toList = (bs.data.toList.drop (j + 2)).take n := by
            simp only [c, extract_toList]; congr 1; omega
          have hlen : c.toList.length = n := by
            rw [hcl, List.length_take, List.length_drop, length_eq]; omega
          refine ⟨c :: v, by simp [c], (valid_cons _ _).2 ⟨⟨by omega, by omega⟩, hv⟩, ?_⟩
          rw [encode_cons, hlen, hs, at?_drop c2, at?_drop c3]
          simp only [List.append_assoc, List.cons_append, List.append_cancel_left_eq,
            List.cons.injEq, true_and]
          rw [← List.take_append_drop n (List.drop (j + 1 + 1) bs.data.toList), List.drop_drop]
          rw [← hcl, show j + 1 + 1 + n = j + 2 + n by omega, at?_drop c4,
            show j + 2 + n + 1 = j + 3 + n by omega, at?_drop c5,
            show j + 3 + n + 1 = j + 4 + n by omega, hd']
        · cases h
      · cases h
  · cases h
termination_by bs.size - i
decreasing_by
  all_goals simp_wf
  all_goals omega

theorem byteArray_eq_of_toList {a b : ByteArray} (h : a.toList = b.toList) : a = b := by
  rw [toList_eq, toList_eq, Array.toList_inj] at h
  exact ByteArray.ext h

theorem drop_after (L l1 l2 : List UInt8) (i : Nat) (h : L.drop i = l1 ++ l2) :
    L.drop (i + l1.length) = l2 := by
  rw [← List.drop_drop, h, List.drop_left]

theorem go_complete (bs : ByteArray) (v : T) (hv : Valid v) :
    ∀ (i : Nat) (acc : Array ByteArray) (rest : List UInt8),
      bs.data.toList.drop i = encode v ++ rest →
      go bs i acc = some (acc.toList ++ v, i + (encode v).length) := by
  induction v with
  | nil =>
    intro i acc rest hl
    rw [encode_nil] at hl
    obtain ⟨hi, h0, hl1⟩ := getElem_of_drop bs i _ _ hl
    obtain ⟨_, _, hl2⟩ := getElem_of_drop bs _ _ _ hl1
    obtain ⟨_, _, hl3⟩ := getElem_of_drop bs _ _ _ hl2
    obtain ⟨_, _, hl4⟩ := getElem_of_drop bs _ _ _ hl3
    rw [go, dif_pos hi, if_pos h0, at?_of_drop hl1, at?_of_drop hl2, at?_of_drop hl3,
      at?_of_drop hl4]
    simp [encode_nil]
  | cons c v ih =>
    intro i acc rest hl
    obtain ⟨⟨p0, p1⟩, hv'⟩ := (valid_cons c v).1 hv
    have ih := ih hv'
    obtain ⟨x, t, hn, hx0⟩ := hexNum_head c.toList.length p0
    have hall := hexNum_allHex c.toList.length
    rw [hn] at hall
    have hxh : isHex x = true := hall x (by simp)
    have hval := hexNum_val c.toList.length
    rw [hn] at hval
    simp only [List.foldl] at hval
    have hstep0 : step 0 x = dv x := by simp [step]
    rw [hstep0] at hval
    rw [encode_cons, hn] at hl
    simp only [List.append_assoc, List.cons_append] at hl
    obtain ⟨hi, hbi, hl1⟩ := getElem_of_drop bs i _ _ hl
    have hloop := hexLoop_complete bs 13 _ (by decide) t (fun y hy => hall y (by simp [hy]))
      (i + 1) (dv x) hl1 (by rw [hval]; exact p1)
    rw [hval] at hloop
    have hj := drop_after _ _ _ _ hl1
    obtain ⟨_, _, hj1⟩ := getElem_of_drop bs _ _ _ hj
    obtain ⟨_, _, hj2⟩ := getElem_of_drop bs _ _ _ hj1
    have hk := drop_after _ _ _ _ hj2
    obtain ⟨_, _, hk1⟩ := getElem_of_drop bs _ _ _ hk
    obtain ⟨_, _, hk2⟩ := getElem_of_drop bs _ _ _ hk1
    have hext : bs.extract (i + 1 + t.length + 2) (i + 1 + t.length + 2 + c.toList.length) = c := by
      apply byteArray_eq_of_toList
      rw [extract_toList, show i + 1 + t.length + 2 = i + 1 + t.length + 1 + 1 by omega, hj2,
        show i + 1 + t.length + 1 + 1 + c.toList.length - (i + 1 + t.length + 1 + 1)
          = c.toList.length by omega, List.take_left]
    have hrec := ih (i + 1 + t.length + 4 + c.toList.length) (acc.push c) rest
      (by rw [show i + 1 + t.length + 4 + c.toList.length
          = i + 1 + t.length + 1 + 1 + c.toList.length + 1 + 1 by omega]; exact hk2)
    rw [go, dif_pos hi, hbi, if_neg hx0, if_pos hxh]
    simp only [hloop]
    rw [dif_pos ⟨p0, p1, at?_of_drop hj, at?_of_drop hj1,
      by rw [show i + 1 + t.length + 2 + c.toList.length
          = i + 1 + t.length + 1 + 1 + c.toList.length by omega]; exact at?_of_drop hk,
      by rw [show i + 1 + t.length + 3 + c.toList.length
          = i + 1 + t.length + 1 + 1 + c.toList.length + 1 by omega]; exact at?_of_drop hk1⟩]
    rw [hext, hrec, encode_cons, hn]
    simp
    omega

theorem parse_sound {bs : ByteArray} {v : T} {n : Nat}
    (h : parse bs = some (v, n)) : Valid v ∧ bs.toList = encode v ++ bs.toList.drop n := by
  obtain ⟨w, rfl, hw, hd⟩ := go_sound bs 0 #[] v n h
  simp only [List.drop_zero] at hd
  rw [toList_eq]
  exact ⟨by simpa using hw, by simpa using hd⟩

theorem parse_complete {v : T} (bs : ByteArray) (rest : List UInt8) (hv : Valid v)
    (he : bs.toList = encode v ++ rest) : parse bs = some (v, (encode v).length) := by
  rw [toList_eq] at he
  have := go_complete bs v hv 0 #[] rest (by simpa using he)
  simpa [parse] using this

end Submission.ChunkedFast
