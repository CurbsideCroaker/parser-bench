import Bench.Spec.ChunkedFast

namespace Submission.ChunkedFast
open Bench.ChunkedFast
open Bench.Chunked (hexNum hexDigit crlf)

private theorem list_loop (bs : ByteArray) (i : Nat) (r : List UInt8) :
    ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
  rw [ByteArray.toList.loop.eq_1]
  split
  next h =>
    rw [list_loop bs (i + 1), List.reverse_cons, List.append_assoc]
    congr 1
    rw [List.drop_eq_getElem_cons (i := i) (l := bs.data.toList) (by simpa using h)]
    simp [ByteArray.get!, getElem!_pos, h]
  next h =>
    rw [List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_lt h), List.append_nil]
termination_by bs.size - i

private theorem list_data (bs : ByteArray) : bs.toList = bs.data.toList := by
  simpa [ByteArray.toList] using list_loop bs 0 []

@[simp] private theorem list_len (bs : ByteArray) : bs.toList.length = bs.size := by
  simp [list_data]

private def slice (bs : ByteArray) (p k : Nat) : ByteArray := bs.extract p (p + k)

private theorem slice_list (bs : ByteArray) (p k : Nat) :
    (slice bs p k).toList = (bs.toList.drop p).take k := by
  simp only [slice, list_data, ByteArray.extract, ByteArray.copySlice, Nat.add_sub_cancel_left]
  change ((#[] : Array UInt8).extract 0 0 ++ bs.data.extract p (p + k) ++
    (#[] : Array UInt8).extract (0 + min k (bs.data.size - p))).toList = _
  simp [Array.toList_extract, List.extract]

private theorem list_injective {a b : ByteArray} (h : a.toList = b.toList) : a = b := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simpa [list_data] using h

private def addDigit (a : Nat) (b : UInt8) : Nat :=
  a * 16 + (if b.toNat < 58 then b.toNat - 48 else b.toNat - 87)

private theorem add_digit (a d : Nat) (hd : d < 16) :
    addDigit a (hexDigit d) = a * 16 + d := by
  simp only [hexDigit, addDigit]
  split <;> simp only [UInt8.toNat_ofNat'] <;> split <;> omega

private theorem digit_ne (d : Nat) (hd : d < 16) : hexDigit d ≠ 13 := by
  intro h
  have e := congrArg UInt8.toNat h
  simp only [hexDigit] at e
  split at e <;> simp only [UInt8.toNat_ofNat', UInt8.toNat_ofNat] at e <;> omega

private theorem num_ne (n : Nat) : ∀ b ∈ hexNum n, b ≠ 13 := by
  rw [hexNum]
  split
  next h => simpa using digit_ne n h
  next h =>
    intro b hb
    simp only [List.mem_append, List.mem_singleton] at hb
    rcases hb with h' | rfl
    · exact num_ne _ _ h'
    · exact digit_ne _ (Nat.mod_lt _ (by decide))
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

private theorem decode_num (n : Nat) : (hexNum n).foldl addDigit 0 = n := by
  rw [hexNum]
  split
  next h => simp [add_digit, h]
  next h =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, decode_num (n / 16),
      add_digit _ _ (Nat.mod_lt _ (by decide : 0 < 16))]
    omega
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

private theorem num_length (k n : Nat) (hn : n < 16 ^ (k + 1)) :
    (hexNum n).length ≤ k + 1 := by
  induction k generalizing n with
  | zero =>
    have h : n < 16 := by simpa using hn
    rw [hexNum, dite_eq_left h]
    simp
  | succ k ih =>
    rw [hexNum]
    split
    · simp
    · have h : n / 16 < 16 ^ (k + 1) := by
        rw [Nat.pow_succ 16 (k + 1)] at hn
        omega
      simpa using ih (n / 16) h

private def guess (bs : ByteArray) (p : Nat) : Nat :=
  (((slice bs p 10).toList).takeWhile (· != 13)).foldl addDigit 0

private theorem guess_eq (bs : ByteArray) (p n : Nat) (r : List UInt8)
    (hn : n < 2 ^ 32) (h : bs.toList.drop p = hexNum n ++ crlf ++ r) :
    guess bs p = n := by
  have hl : (hexNum n).length ≤ 8 := num_length 7 n hn
  have hl' : (hexNum n).length ≤ 10 := by omega
  have hm : 10 - (hexNum n).length = (10 - (hexNum n).length - 1) + 1 := by omega
  unfold guess
  rw [slice_list, h, List.append_assoc, List.take_append, List.take_of_length_le hl',
    hm, List.takeWhile_append_of_pos (by simpa using num_ne n)]
  simpa [crlf] using decode_num n


private def header (n : Nat) := hexNum n ++ crlf

private def wire (c : ByteArray) := header c.size ++ c.toList ++ crlf

private def fits (bs : ByteArray) (p : Nat) (s : List UInt8) : Bool :=
  (slice bs p s.length).toList == s

private theorem fits_sound {bs : ByteArray} {p : Nat} {s : List UInt8}
    (h : fits bs p s = true) : bs.toList.drop p = s ++ bs.toList.drop (p + s.length) := by
  have hh : (bs.toList.drop p).take s.length = s := by simpa [fits, slice_list] using h
  have he := List.take_append_drop s.length (bs.toList.drop p)
  rwa [hh, List.drop_drop, eq_comm] at he

private theorem slice_complete {bs : ByteArray} {p : Nat} {s r : List UInt8}
    (h : bs.toList.drop p = s ++ r) : (slice bs p s.length).toList = s := by
  rw [slice_list, h, List.take_left]

private theorem fits_complete {bs : ByteArray} {p : Nat} {s r : List UInt8}
    (h : bs.toList.drop p = s ++ r) : fits bs p s = true := by
  simp [fits, slice_complete h]

private theorem after_prefix {bs : ByteArray} {p : Nat} {s r : List UInt8}
    (h : bs.toList.drop p = s ++ r) : bs.toList.drop (p + s.length) = r := by
  rw [← List.drop_drop, h, List.drop_left]

private def readOne (bs : ByteArray) (p : Nat) : Option (ByteArray × Nat) :=
  let n := guess bs p
  if n < 2 ^ 32 then
    let h := header n
    let start := p + h.length
    let stop := start + n
    if fits bs p h && fits bs stop crlf then
      let c := slice bs start n
      if c.size = n then some (c, stop + crlf.length) else none
    else none
  else none

private theorem one_sound {bs : ByteArray} {p q : Nat} {c : ByteArray}
    (h : readOne bs p = some (c, q)) :
    c.size < 2 ^ 32 ∧ q = p + (wire c).length ∧
      bs.toList.drop p = wire c ++ bs.toList.drop q := by
  simp only [readOne] at h
  split at h <;> try contradiction
  next hn =>
    split at h <;> try contradiction
    next hm =>
      obtain ⟨hh, ht⟩ := Bool.and_eq_true_iff.mp hm
      have h₁ := fits_sound hh
      have h₃ := fits_sound ht
      split at h <;> try contradiction
      next hs =>
        cases h
        let n := guess bs p
        let start := p + (header n).length
        have h₂ := List.take_append_drop n (bs.toList.drop start)
        rw [← slice_list, List.drop_drop] at h₂
        refine ⟨by omega, ?_, ?_⟩
        · simp [wire, hs, Nat.add_assoc]
        · change bs.toList.drop p = wire (slice bs start n) ++ _
          change bs.toList.drop p = header n ++ bs.toList.drop start at h₁
          change bs.toList.drop (start + n) = crlf ++ _ at h₃
          rw [h₁, ← h₂, h₃]
          change (slice bs start n).size = n at hs
          simp only [wire, hs, List.append_assoc]

private theorem one_complete {bs : ByteArray} {p : Nat} {c : ByteArray} {r : List UInt8}
    (hn : c.size < 2 ^ 32) (h : bs.toList.drop p = wire c ++ r) :
    readOne bs p = some (c, p + (wire c).length) := by
  let hd := header c.size
  let start := p + hd.length
  have hh : bs.toList.drop p = hd ++ (c.toList ++ (crlf ++ r)) := by
    simpa [hd, wire, List.append_assoc] using h
  have hg := guess_eq bs p c.size (c.toList ++ (crlf ++ r)) hn (by
    simpa only [hd, header] using hh)
  have h₂ : bs.toList.drop start = c.toList ++ (crlf ++ r) := after_prefix hh
  have h₃ := after_prefix h₂
  rw [list_len] at h₃
  have hc : slice bs start c.size = c := list_injective (by
    simpa only [list_len] using slice_complete h₂)
  unfold readOne
  rw [hg, ite_eq_left hn]
  change (if fits bs p hd && fits bs (start + c.size) crlf then _ else _) = _
  rw [fits_complete hh, fits_complete h₃]
  simp [hc, start, hd, wire, Nat.add_assoc]


private theorem empty_list : ByteArray.empty.toList = [] := by
  rw [list_data]
  rfl

private theorem eq_empty {c : ByteArray} (h : c.size = 0) : c = ByteArray.empty := by
  apply list_injective
  rw [empty_list, ← List.length_eq_zero_iff, list_len, h]

private theorem encode_nil : encode [] = wire ByteArray.empty := by
  simp [encode, Bench.Chunked.encode, Bench.Chunked.encodeChunks, wire,
    header, hexNum, hexDigit, crlf]

private theorem encode_cons (c : ByteArray) (cs : T) : encode (c :: cs) = wire c ++ encode cs := by
  simp [encode, Bench.Chunked.encode, Bench.Chunked.encodeChunks, wire, header, List.append_assoc]

private theorem valid_cons (c : ByteArray) (cs : T) :
    Valid (c :: cs) ↔ (0 < c.size ∧ c.size < 2 ^ 32) ∧ Valid cs := by
  simp [Valid, Bench.Chunked.Valid]

private theorem wire_pos (c : ByteArray) : 0 < (wire c).length := by
  simp [wire, crlf]
  omega

private def loop (bs : ByteArray) : Nat → Nat → T → Option (T × Nat)
  | 0, _, _ => none
  | fuel + 1, p, acc =>
    match readOne bs p with
    | none => none
    | some (c, q) =>
      if c.size = 0 then some (acc.reverse, q)
      else loop bs fuel q (c :: acc)

def parse (bs : ByteArray) : Option (T × Nat) :=
  loop bs (bs.size + 1) 0 []

private theorem loop_sound {bs : ByteArray} {fuel p : Nat} {acc v : T} {n : Nat}
    (h : loop bs fuel p acc = some (v, n)) :
    ∃ cs, v = acc.reverse ++ cs ∧ Valid cs ∧ bs.toList.drop p = encode cs ++ bs.toList.drop n := by
  induction fuel generalizing p acc with
  | zero => simp [loop] at h
  | succ fuel ih =>
    cases hr : readOne bs p with
    | none => simp [loop, hr] at h
    | some pair =>
      obtain ⟨c, q⟩ := pair
      obtain ⟨hrange, _, hp⟩ := one_sound hr
      by_cases hz : c.size = 0
      · simp only [loop, hr, hz, ite_true, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨[], by simp, by simp [Valid, Bench.Chunked.Valid], ?_⟩
        rwa [encode_nil, ← eq_empty hz]
      · simp only [loop, hr, hz, ite_false] at h
        obtain ⟨cs, hv, hcs, he⟩ := ih h
        refine ⟨c :: cs, ?_, (valid_cons ..).2 ⟨⟨by omega, hrange⟩, hcs⟩, ?_⟩
        · simpa [List.reverse_cons, List.append_assoc] using hv
        · rw [encode_cons, hp, he, List.append_assoc]

private theorem length_bound (cs : T) : cs.length ≤ (encode cs).length := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have hp := wire_pos c
    rw [encode_cons, List.length_append, List.length_cons]
    omega

private theorem loop_complete (bs : ByteArray) (cs : T) (p fuel : Nat) (acc : T)
    (r : List UInt8) (hf : cs.length < fuel) (hv : Valid cs)
    (he : bs.toList.drop p = encode cs ++ r) :
    loop bs fuel p acc = some (acc.reverse ++ cs, p + (encode cs).length) := by
  induction cs generalizing p fuel acc with
  | nil =>
    cases fuel with
    | zero => contradiction
    | succ f =>
      rw [encode_nil] at he ⊢
      have hr := one_complete (c := ByteArray.empty) (by decide) he
      simp [loop, hr]
  | cons c cs ih =>
    cases fuel with
    | zero => contradiction
    | succ f =>
      obtain ⟨⟨hpos, hbound⟩, hvalid⟩ := (valid_cons ..).1 hv
      rw [encode_cons, List.append_assoc] at he
      have hr := one_complete hbound he
      have hnext := after_prefix he
      have hf' : cs.length < f := by simpa using hf
      simp only [loop, hr, Nat.ne_of_gt hpos, ite_false]
      rw [ih _ _ _ hf' hvalid hnext, encode_cons]
      simp [List.reverse_cons, List.append_assoc, Nat.add_assoc]

theorem parse_sound {bs : ByteArray} {v : T} {n : Nat}
    (h : parse bs = some (v, n)) : Valid v ∧ bs.toList = encode v ++ bs.toList.drop n := by
  obtain ⟨cs, hcs, hv, he⟩ := loop_sound h
  simpa using hcs ▸ And.intro hv he

theorem parse_complete {v : T} (bs : ByteArray) (rest : List UInt8) (hv : Valid v)
    (he : bs.toList = encode v ++ rest) : parse bs = some (v, (encode v).length) := by
  have hl := congrArg List.length he
  simp only [list_len, List.length_append] at hl
  have hf := length_bound v
  simpa [parse] using loop_complete bs v 0 (bs.size + 1) [] rest (by omega) hv (by simpa using he)

end Submission.ChunkedFast
