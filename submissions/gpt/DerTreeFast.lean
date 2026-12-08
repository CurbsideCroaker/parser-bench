import Bench.Spec.DerTreeFast

namespace Submission.DerTreeFast
open Bench.DerTreeFast
open Bench.DerTree (encodeLen)

private theorem loop_list (bs : ByteArray) (i : Nat) (acc : List UInt8) :
    ByteArray.toList.loop bs i acc = acc.reverse ++ bs.data.toList.drop i := by
  rw [ByteArray.toList.loop.eq_1]
  split
  next h =>
    rw [loop_list bs (i + 1), List.reverse_cons, List.append_assoc,
        List.drop_eq_getElem_cons (l := bs.data.toList) (i := i) (by simpa using h)]
    simp only [List.singleton_append, Array.getElem_toList]
    have hi : i < bs.data.size := h
    change acc.reverse ++ bs.data[i]! :: _ = _
    rw [getElem!_pos bs.data i hi]
  next h => simp [List.drop_eq_nil_of_le (as := bs.data.toList) (i := i) (by simpa using Nat.le_of_not_gt h)]
termination_by bs.size - i

private theorem bytes_list (bs : ByteArray) : bs.toList = bs.data.toList := by
  simpa [ByteArray.toList] using loop_list bs 0 []

private theorem slice_list (bs : ByteArray) (p n : Nat) :
    (bs.extract p (p+n)).toList = (bs.toList.drop p).take n := by
  simp [bytes_list, ByteArray.data_extract, Array.toList_extract, List.extract]

private theorem bytes_ext {a b : ByteArray} (h : a.toList = b.toList) : a = b :=
  ByteArray.ext (Array.toList_inj.mp (by simpa only [bytes_list] using h))

private def AtPos (bs : ByteArray) (p : Nat) (xs : List UInt8) : Prop :=
  xs <+: bs.toList.drop p

private theorem at_slice {bs : ByteArray} {p : Nat} {xs : List UInt8} (h : AtPos bs p xs) :
    (bs.extract p (p + xs.length)).toList = xs := by
  rw [slice_list, ← List.prefix_iff_eq_take.mp h]

private theorem at_append {bs : ByteArray} {p : Nat} {xs ys : List UInt8} :
    AtPos bs p (xs ++ ys) ↔ AtPos bs p xs ∧ AtPos bs (p + xs.length) ys := by
  unfold AtPos
  rw [← List.drop_drop]
  constructor
  · rintro ⟨zs, he⟩
    rw [← he, List.append_assoc, List.drop_left]
    exact ⟨List.prefix_append .., List.prefix_append ..⟩
  · rintro ⟨⟨zs, he⟩, hy⟩
    rw [← he, List.drop_left] at hy
    obtain ⟨ws, rfl⟩ := hy
    exact ⟨ws, by rw [List.append_assoc, he]⟩

private def number (xs : List UInt8) := xs.foldl (fun a b => a * 256 + b.toNat) 0

private theorem be_length (k n : Nat) : (Bench.be k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [Bench.be, ih]

private theorem number_be (k n : Nat) (h : n < 256^k) : number (Bench.be k n) = n := by
  induction k generalizing n with
  | zero => simp at h; subst n; rfl
  | succ k ih =>
    have hd : n / 256 < 256^k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using h)
    change number (Bench.be k (n/256) ++ [UInt8.ofNat (n%256)]) = n
    simp only [number, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change number (Bench.be k (n/256)) * 256 + _ = n
    rw [ih _ hd, UInt8.toNat_ofNat']
    omega

private def guess : List UInt8 → Nat
  | [] => 0
  | b :: tail => if b.toNat < 128 then b.toNat else number (tail.take (b.toNat - 128))

private theorem guess_long (b : UInt8) (k n : Nat) (r : List UInt8)
    (hb : b.toNat = 128 + k) (hn : n < 256^k) :
    guess (b :: (Bench.be k n ++ r)) = n := by
  have hk := be_length k n
  simp only [guess, hb, show ¬128+k < 128 by omega, ite_false, Nat.add_sub_cancel_left]
  have ht : (Bench.be k n ++ r).take k = Bench.be k n := by
    simpa only [hk] using (List.take_left (l₁ := Bench.be k n) (l₂ := r))
  rw [ht, number_be _ _ hn]

private theorem guess_good (n : Nat) (r : List UInt8) (hn : n < 2^32) :
    guess (encodeLen n ++ r) = n := by
  unfold encodeLen
  split
  next h => simp [guess, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (show n < 2^8 by omega), h]
  split
  next h => exact guess_long 0x81 1 n r rfl h
  split
  next h => exact guess_long 0x82 2 n r rfl h
  split
  next h => exact guess_long 0x83 3 n r rfl h
  next => exact guess_long 0x84 4 n r rfl hn

private def hdr (t : UInt8) (n : Nat) := t :: encodeLen n

private theorem hdr_bound (t : UInt8) (n : Nat) : (hdr t n).length ≤ 6 := by
  unfold hdr encodeLen
  split <;> (repeat' split) <;> simp [be_length]

private def header : List UInt8 → Option (UInt8 × Nat)
  | [] => none
  | t :: r =>
    let n := guess r
    if n < 2^32 ∧ (encodeLen n).isPrefixOf r then some (t,n) else none

private theorem header_ok {xs : List UInt8} {t : UInt8} {n : Nat}
    (h : header xs = some (t,n)) : n < 2^32 ∧ hdr t n <+: xs := by
  cases xs with
  | nil => contradiction
  | cons a r =>
    simp only [header] at h
    split at h
    next hc =>
      cases h
      exact ⟨hc.1, List.cons_prefix_cons.mpr ⟨rfl,List.isPrefixOf_iff_prefix.mp hc.2⟩⟩
    next => contradiction

private theorem header_good {xs : List UInt8} {t : UInt8} {n : Nat}
    (hn : n < 2^32) (h : hdr t n <+: xs) : header xs = some (t,n) := by
  obtain ⟨r, rfl⟩ := h
  simp [hdr, header, guess_good _ _ hn, hn, List.isPrefixOf_iff_prefix, List.prefix_append]



private def readHeader (bs : ByteArray) (p : Nat) :=
  header (bs.extract p (p + 6)).toList

private theorem readHeader_ok {bs : ByteArray} {p : Nat} {t : UInt8} {n : Nat}
    (h : readHeader bs p = some (t,n)) : n < 2^32 ∧ AtPos bs p (hdr t n) := by
  obtain ⟨hn, hpre⟩ := header_ok h
  rw [slice_list] at hpre
  exact ⟨hn, (List.prefix_take_iff.mp hpre).1⟩

private theorem readHeader_good {bs : ByteArray} {p : Nat} {t : UInt8} {n : Nat}
    (hn : n < 2^32) (h : AtPos bs p (hdr t n)) : readHeader bs p = some (t,n) := by
  apply header_good hn
  rw [slice_list]
  exact List.prefix_take_iff.mpr ⟨h, hdr_bound ..⟩

private def forestBytes (cs : List Node) := Bench.DerTree.encodeList (toTreeList cs)
private def forestValid (cs : List Node) := Bench.DerTree.ValidList (toTreeList cs)

private theorem enc_prim (t : UInt8) (c : ByteArray) :
    encode (.prim t c) = hdr t c.toList.length ++ c.toList := by
  simp [encode, toTree, Bench.DerTree.encode, hdr]

private theorem enc_cons (t : UInt8) (cs : List Node) :
    encode (.cons t cs) = hdr t (forestBytes cs).length ++ forestBytes cs := by
  simp [encode, toTree, Bench.DerTree.encode, hdr, forestBytes]

private theorem valid_prim (t : UInt8) (c : ByteArray) :
    Valid (.prim t c) ↔ t.toNat % 32 ≠ 31 ∧ t.toNat / 32 % 2 = 0 ∧ c.toList.length < 2^32 := by
  simp [Valid, toTree, Bench.DerTree.ValidNode]

private theorem valid_cons (t : UInt8) (cs : List Node) :
    Valid (.cons t cs) ↔ t.toNat % 32 ≠ 31 ∧ t.toNat / 32 % 2 = 1 ∧
      (forestBytes cs).length < 2^32 ∧ forestValid cs := by
  simp [Valid, toTree, Bench.DerTree.ValidNode, forestBytes, forestValid]

private theorem forest_nil : forestBytes [] = [] := by
  simp [forestBytes, toTreeList, Bench.DerTree.encodeList]

private theorem forest_cons (v : Node) (cs : List Node) :
    forestBytes (v :: cs) = encode v ++ forestBytes cs := by
  simp [forestBytes, toTreeList, Bench.DerTree.encodeList, encode]

private theorem forest_valid_nil : forestValid [] := by
  simp [forestValid, toTreeList, Bench.DerTree.ValidList]

private theorem forest_valid_cons (v : Node) (cs : List Node) :
    forestValid (v :: cs) ↔ Valid v ∧ forestValid cs := by
  simp [forestValid, Valid, toTreeList, Bench.DerTree.ValidList]

private theorem enc_pos (v : Node) : 0 < (encode v).length := by
  cases v <;> simp [enc_prim, enc_cons, hdr]

-- Cursors are absolute offsets. Children share the parent array and each
-- forest must end exactly at its enclosing payload boundary.
mutual
private def readNode (bs : ByteArray) : Nat → Nat → Nat → Option (Node × Nat)
  | 0, _, _ => none
  | fuel+1, p, limit =>
    match readHeader bs p with
    | none => none
    | some (t,n) =>
      let start := p + (hdr t n).length
      let stop := start + n
      if t.toNat % 32 ≠ 31 ∧ stop ≤ limit then
        if t.toNat / 32 % 2 = 0 then some (.prim t (bs.extract start stop), stop)
        else
          match readForest bs fuel start stop with
          | none => none
          | some cs => some (.cons t cs, stop)
      else none

private def readForest (bs : ByteArray) : Nat → Nat → Nat → Option (List Node)
  | 0, _, _ => none
  | fuel+1, p, limit =>
    if p = limit then some []
    else
      match readNode bs fuel p limit with
      | none => none
      | some (v,q) =>
        match readForest bs fuel q limit with
        | none => none
        | some cs => some (v :: cs)
end

def parse (bs : ByteArray) : Option (T × Nat) :=
  readNode bs (2 * bs.size + 2) 0 bs.size

private theorem slice_ok (bs : ByteArray) (p n : Nat) (h : p+n ≤ bs.size) :
    (bs.extract p (p+n)).toList.length = n ∧ AtPos bs p (bs.extract p (p+n)).toList := by
  rw [slice_list]
  constructor
  · have hs : bs.toList.length = bs.size := by simp [bytes_list]
    simp only [List.length_take, List.length_drop, hs]
    omega
  · exact List.take_prefix ..

mutual
private theorem node_sound (bs : ByteArray) (fuel p limit : Nat) (v : Node) (q : Nat)
    (hlim : limit ≤ bs.size) (h : readNode bs fuel p limit = some (v,q)) :
    Valid v ∧ AtPos bs p (encode v) ∧ q = p + (encode v).length := by
  cases fuel with
  | zero => simp [readNode] at h
  | succ fuel =>
    simp only [readNode] at h
    split at h
    next => contradiction
    next t n hh =>
      obtain ⟨hn, hp⟩ := readHeader_ok hh
      split at h
      next hg =>
        split at h
        next ht =>
          cases h
          obtain ⟨hlen, hpre⟩ := slice_ok bs (p + (hdr t n).length) n (Nat.le_trans hg.2 hlim)
          rw [valid_prim, enc_prim, hlen, at_append, List.length_append, hlen]
          exact ⟨⟨hg.1, ht, hn⟩, ⟨hp, hpre⟩, by omega⟩
        next ht =>
          split at h
          next => contradiction
          next cs hc =>
            cases h
            obtain ⟨hv, hpre, he⟩ := forest_sound bs fuel _ _ cs (Nat.le_trans hg.2 hlim) hc
            have hlen : (forestBytes cs).length = n := by omega
            rw [valid_cons, enc_cons, hlen, at_append, List.length_append, hlen]
            exact ⟨⟨hg.1, by omega, hn, hv⟩, ⟨hp, hpre⟩, by omega⟩
      next => contradiction
termination_by fuel

private theorem forest_sound (bs : ByteArray) (fuel p limit : Nat) (cs : List Node)
    (hlim : limit ≤ bs.size) (h : readForest bs fuel p limit = some cs) :
    forestValid cs ∧ AtPos bs p (forestBytes cs) ∧ limit = p + (forestBytes cs).length := by
  cases fuel with
  | zero => simp [readForest] at h
  | succ fuel =>
    simp only [readForest] at h
    split at h
    next hp =>
      cases h
      rw [forest_nil]
      exact ⟨forest_valid_nil, List.nil_prefix, by simp [hp]⟩
    next =>
      split at h
      next => contradiction
      next v q hv =>
        split at h
        next => contradiction
        next vs hs =>
          cases h
          obtain ⟨hvv, hp, rfl⟩ := node_sound bs fuel _ _ v q hlim hv
          obtain ⟨hvs, hq, he⟩ := forest_sound bs fuel _ _ vs hlim hs
          rw [forest_valid_cons, forest_cons, at_append, List.length_append]
          exact ⟨⟨hvv,hvs⟩, ⟨hp,hq⟩, by omega⟩
termination_by fuel
end

theorem parse_sound {bs : ByteArray} {v : T} {n : Nat}
    (h : parse bs = some (v, n)) : Valid v ∧ bs.toList = encode v ++ bs.toList.drop n := by
  obtain ⟨hv, hp, he⟩ := node_sound bs _ 0 bs.size v n (Nat.le_refl _) h
  simp only [Nat.zero_add] at he
  have hp' : encode v <+: bs.toList := by simpa [AtPos] using hp
  exact ⟨hv, he ▸ (List.prefix_iff_eq_append.mp hp').symm⟩

private theorem hdr_pos (t : UInt8) (n : Nat) : 0 < (hdr t n).length := by simp [hdr]

mutual
private theorem node_complete (bs : ByteArray) (fuel p limit : Nat) (v : Node)
    (hv : Valid v) (hp : AtPos bs p (encode v))
    (hb : p + (encode v).length ≤ limit) (hf : 2 * (encode v).length + 1 ≤ fuel) :
    readNode bs fuel p limit = some (v, p + (encode v).length) := by
  cases fuel with
  | zero => omega
  | succ fuel =>
    cases v with
    | prim t c =>
      obtain ⟨htag, hprim, hn⟩ := (valid_prim ..).mp hv
      rw [enc_prim, at_append] at hp
      obtain ⟨ht, hc⟩ := hp
      have hh := readHeader_good hn ht
      have he := bytes_ext (at_slice hc)
      rw [enc_prim, List.length_append, ← Nat.add_assoc] at hb ⊢
      simp [readNode, hh, htag, hb, hprim, he]
    | cons t cs =>
      obtain ⟨htag, hcons, hn, hvcs⟩ := (valid_cons ..).mp hv
      rw [enc_cons, at_append] at hp
      obtain ⟨ht, hc⟩ := hp
      have hh := readHeader_good hn ht
      rw [enc_cons, List.length_append] at hf
      have hfcs : 2 * (forestBytes cs).length + 2 ≤ fuel := by
        have := hdr_pos t (forestBytes cs).length
        omega
      have hcs := forest_complete bs fuel _ cs hvcs hc hfcs
      rw [enc_cons, List.length_append, ← Nat.add_assoc] at hb ⊢
      simp [readNode, hh, htag, hb, hcons, hcs]
termination_by fuel

private theorem forest_complete (bs : ByteArray) (fuel p : Nat) (cs : List Node)
    (hv : forestValid cs) (hp : AtPos bs p (forestBytes cs))
    (hf : 2 * (forestBytes cs).length + 2 ≤ fuel) :
    readForest bs fuel p (p + (forestBytes cs).length) = some cs := by
  cases fuel with
  | zero => omega
  | succ fuel =>
    cases cs with
    | nil => simp [readForest, forest_nil]
    | cons v vs =>
      obtain ⟨hvv, hvs⟩ := (forest_valid_cons ..).mp hv
      rw [forest_cons, at_append] at hp
      obtain ⟨hpv, hps⟩ := hp
      rw [forest_cons, List.length_append] at hf ⊢
      have hvpos := enc_pos v
      have hne : p ≠ p + ((encode v).length + (forestBytes vs).length) := by omega
      have hnode := node_complete bs fuel p (p + ((encode v).length + (forestBytes vs).length))
        v hvv hpv (by omega) (by omega)
      have htail := forest_complete bs fuel _ vs hvs hps (by omega)
      rw [Nat.add_assoc] at htail
      simp only [readForest, ite_eq_right hne, hnode, htail]
termination_by fuel
end

theorem parse_complete {v : T} (bs : ByteArray) (rest : List UInt8) (hv : Valid v)
    (he : bs.toList = encode v ++ rest) : parse bs = some (v, (encode v).length) := by
  have hp : AtPos bs 0 (encode v) := by
    simp [AtPos, he]
  have hb : (encode v).length ≤ bs.size := by
    have hl := congrArg List.length he
    simp [bytes_list] at hl
    omega
  simpa [parse] using node_complete bs (2*bs.size+2) 0 bs.size v hv hp (by omega) (by omega)

end Submission.DerTreeFast