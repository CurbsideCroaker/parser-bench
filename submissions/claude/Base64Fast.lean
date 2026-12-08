import Bench.Spec.Base64Fast

namespace Submission.Base64Fast
open Bench.Base64Fast
open Bench.Base64Line (sym pad enc)

def dec (c : UInt8) : UInt8 :=
  if c ≤ 90 then
    if 65 ≤ c then c - 65
    else if c ≤ 57 then
      if 48 ≤ c then c + 4
      else if c = 43 then 62
      else if c = 47 then 63
      else 255
    else 255
  else if c ≤ 122 then
    if 97 ≤ c then c - 71 else 255
  else 255

def go (bs : ByteArray) (i : Nat) (out : ByteArray) : Option (ByteArray × Nat) :=
  if h0 : i < bs.size then
    if bs[i] = 10 then some (out, i + 1)
    else if h3 : i + 3 < bs.size then
      let a := dec bs[i]
      let b := dec bs[i+1]
      if a < 64 ∧ b < 64 then
        let x := a * 4 + b / 16
        if bs[i+2] = 61 then
          if h4 : i + 4 < bs.size then
            if bs[i+3] = 61 ∧ b % 16 = 0 ∧ bs[i+4] = 10 then some (out.push x, i + 5) else none
          else none
        else
          let c := dec bs[i+2]
          if c < 64 then
            let y := b * 16 + c / 4
            if bs[i+3] = 61 then
              if h4 : i + 4 < bs.size then
                if c % 4 = 0 ∧ bs[i+4] = 10 then some ((out.push x).push y, i + 5) else none
              else none
            else
              let d := dec bs[i+3]
              if d < 64 then
                go bs (i + 4) (((out.push x).push y).push (c * 64 + d))
              else none
          else none
      else none
    else none
  else none
termination_by bs.size - i

def parse : ByteArray → Option (T × Nat) :=
  fun bs => go bs 0 (ByteArray.emptyWithCapacity (bs.size / 4 * 3 + 3))

/-! ## Decoding table facts -/

set_option maxRecDepth 100000 in
theorem sym_dec_aux : ∀ n, n < 256 → (dec (UInt8.ofNat n)).toNat < 64 →
    sym (dec (UInt8.ofNat n)).toNat = UInt8.ofNat n := by
  decide

set_option maxRecDepth 100000 in
theorem dec_sym_aux : ∀ n, n < 64 → (dec (sym n)).toNat = n := by
  decide

set_option maxRecDepth 100000 in
theorem sym_ne_aux : ∀ n, n < 64 → sym n ≠ 10 ∧ sym n ≠ 61 := by
  decide

theorem sym_dec (c : UInt8) (h : (dec c).toNat < 64) : sym (dec c).toNat = c := by
  have := sym_dec_aux c.toNat (UInt8.toNat_lt c)
  simp only [UInt8.ofNat_toNat] at this
  exact this h

theorem dec_sym {n : Nat} (h : n < 64) : (dec (sym n)).toNat = n := dec_sym_aux n h
theorem sym_ne10 {n : Nat} (h : n < 64) : sym n ≠ 10 := (sym_ne_aux n h).1
theorem sym_ne61 {n : Nat} (h : n < 64) : sym n ≠ 61 := (sym_ne_aux n h).2

/-! ## Lists -/

theorem toList_loop (bs : ByteArray) : ∀ k i r, bs.size - i = k →
    ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
  intro k
  induction k with
  | zero =>
    intro i r hk
    rw [ByteArray.toList.loop.eq_1]; simp only [show ¬ i < bs.size by omega, ite_false]
    rw [List.drop_eq_nil_of_le (by simp [ByteArray.size_data]; omega)]
    simp
  | succ k ih =>
    intro i r hk
    have hi : i < bs.size := by omega
    rw [ByteArray.toList.loop.eq_1]; simp only [hi, ite_true]; rw [ih (i+1) _ (by omega)]
    have hi' : i < bs.data.toList.length := by simp [ByteArray.size_data]; exact hi
    rw [List.drop_eq_getElem_cons hi' (l := bs.data.toList)]
    simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
    congr 2
    cases bs
    simp only [ByteArray.get!]; exact getElem!_pos _ i hi

theorem toList_eq (bs : ByteArray) : bs.toList = bs.data.toList := by
  rw [ByteArray.toList, toList_loop bs _ 0 [] rfl]
  simp

theorem getElem_eq (bs : ByteArray) (i : Nat) (h : i < bs.size) :
    bs[i] = bs.data.toList[i]'(by simp [ByteArray.size_data]; exact h) := by
  rw [ByteArray.getElem_eq_getElem_data, Array.getElem_toList]

theorem drop_cons {L : List UInt8} {i : Nat} {x : UInt8} {t : List UInt8}
    (h : L.drop i = x :: t) : ∃ hi : i < L.length, L[i] = x ∧ L.drop (i+1) = t := by
  have hi : i < L.length := by
    false_or_by_contra
    rw [List.drop_eq_nil_of_le (by omega)] at h
    cases h
  refine ⟨hi, ?_⟩
  rw [List.drop_eq_getElem_cons hi] at h
  injection h with h1 h2
  exact ⟨h1, h2⟩


theorem drop4 {L : List UInt8} {i : Nat} {x0 x1 x2 x3 : UInt8} {t : List UInt8}
    (h : L.drop i = x0 :: x1 :: x2 :: x3 :: t) :
    i + 3 < L.length ∧ L[i]? = some x0 ∧ L[i+1]? = some x1 ∧ L[i+2]? = some x2 ∧ L[i+3]? = some x3 ∧
      L.drop (i+4) = t := by
  obtain ⟨h0, e0, h⟩ := drop_cons h
  obtain ⟨h1, e1, h⟩ := drop_cons h
  obtain ⟨h2, e2, h⟩ := drop_cons h
  obtain ⟨h3, e3, h⟩ := drop_cons h
  refine ⟨h3, ?_, ?_, ?_, ?_, h⟩ <;> simp [*]


theorem getB {bs : ByteArray} {i : Nat} {x : UInt8} (hi : i < bs.size)
    (h : bs.data.toList[i]? = some x) : bs[i] = x := by
  rw [getElem_eq]
  rw [List.getElem?_eq_getElem (by simp [ByteArray.size_data]; exact hi)] at h
  exact Option.some.inj h

theorem go_complete (bs : ByteArray) (l : List UInt8) : ∀ (i : Nat) (out : ByteArray) (rest : List UInt8),
    bs.data.toList.drop i = enc l ++ 10 :: rest →
    ∃ w, go bs i out = some (w, i + (enc l).length + 1) ∧ w.data.toList = out.data.toList ++ l := by
  have hsz : bs.data.toList.length = bs.size := by simp [ByteArray.size_data]
  induction l using Bench.Base64Line.enc.induct with
  | case1 =>
    intro i out rest h
    simp only [enc, List.nil_append] at h
    obtain ⟨hi, e0, -⟩ := drop_cons h
    have h0 : i < bs.size := by omega
    have b0 : bs[i] = 10 := by rw [getElem_eq]; exact e0
    rw [go]
    simp [h0, b0, enc]
  | case2 x =>
    intro i out rest h
    simp only [enc, List.cons_append, List.nil_append] at h
    obtain ⟨hl, e0, e1, e2, e3, h⟩ := drop4 h
    obtain ⟨hl4, e4, -⟩ := drop_cons h
    have h3 : i + 3 < bs.size := by omega
    have h4 : i + 4 < bs.size := by omega
    have hx := UInt8.toNat_lt x
    have b0 := getB (by omega) e0
    have b1 := getB (by omega) e1
    have b2 := getB (by omega) e2
    have b3 := getB (by omega) e3
    have b4 : bs[i+4] = 10 := by rw [getElem_eq]; exact e4
    have d0 : (dec bs[i]).toNat = x.toNat / 4 := by rw [b0]; exact dec_sym (by omega)
    have d1 : (dec bs[i+1]).toNat = x.toNat % 4 * 16 := by rw [b1]; exact dec_sym (by omega)
    have n0 : ¬ bs[i] = 10 := by rw [b0]; exact sym_ne10 (by omega)
    have c1 : dec bs[i] < 64 := by simp [UInt8.lt_iff_toNat_lt, d0]; omega
    have c2 : dec bs[i+1] < 64 := by simp [UInt8.lt_iff_toNat_lt, d1]; omega
    have c3 : dec bs[i+1] % 16 = 0 := by rw [← UInt8.toNat_inj]; simp [d1]
    have c4 : bs[i+2] = 61 := b2
    have c5 : bs[i+3] = 61 := b3
    rw [go]
    simp only [show i < bs.size by omega, h3, h4, n0, c1, c2, c3, c4, c5, b4, dite_true, ite_true, ite_false, and_self]
    refine ⟨_, rfl, ?_⟩
    simp only [ByteArray.data_push, Array.toList_push, List.append_cancel_left_eq, List.cons.injEq, and_true]
    rw [← UInt8.toNat_inj]
    simp [d0, d1]
    omega
  | case3 x y =>
    intro i out rest h
    simp only [enc, List.cons_append, List.nil_append] at h
    obtain ⟨hl, e0, e1, e2, e3, h⟩ := drop4 h
    obtain ⟨hl4, e4, -⟩ := drop_cons h
    have h3 : i + 3 < bs.size := by omega
    have h4 : i + 4 < bs.size := by omega
    have hx := UInt8.toNat_lt x
    have hy := UInt8.toNat_lt y
    have b0 := getB (by omega) e0
    have b1 := getB (by omega) e1
    have b2 := getB (by omega) e2
    have b3 := getB (by omega) e3
    have b4 : bs[i+4] = 10 := by rw [getElem_eq]; exact e4
    have d0 : (dec bs[i]).toNat = x.toNat / 4 := by rw [b0]; exact dec_sym (by omega)
    have d1 : (dec bs[i+1]).toNat = x.toNat % 4 * 16 + y.toNat / 16 := by
      rw [b1]; exact dec_sym (by omega)
    have d2 : (dec bs[i+2]).toNat = y.toNat % 16 * 4 := by rw [b2]; exact dec_sym (by omega)
    have n0 : ¬ bs[i] = 10 := by rw [b0]; exact sym_ne10 (by omega)
    have n2 : ¬ bs[i+2] = 61 := by rw [b2]; exact sym_ne61 (by omega)
    have c1 : dec bs[i] < 64 := by simp [UInt8.lt_iff_toNat_lt, d0]; omega
    have c2 : dec bs[i+1] < 64 := by simp [UInt8.lt_iff_toNat_lt, d1]; omega
    have c3 : dec bs[i+2] < 64 := by simp [UInt8.lt_iff_toNat_lt, d2]; omega
    have c4 : dec bs[i+2] % 4 = 0 := by rw [← UInt8.toNat_inj]; simp [d2]
    have c5 : bs[i+3] = 61 := b3
    rw [go]
    simp only [show i < bs.size by omega, h3, h4, n0, n2, c1, c2, c3, c4, c5, b4, dite_true, ite_true,
      ite_false, and_self]
    refine ⟨_, rfl, ?_⟩
    simp only [ByteArray.data_push, Array.toList_push, List.append_assoc, List.singleton_append,
      List.append_cancel_left_eq, List.cons.injEq, and_true]
    constructor
    · rw [← UInt8.toNat_inj]
      simp [d0, d1]
      omega
    · rw [← UInt8.toNat_inj]
      simp [d1, d2]
      omega
  | case4 x y z l ih =>
    intro i out rest h
    simp only [enc, List.cons_append] at h
    obtain ⟨hl, e0, e1, e2, e3, h⟩ := drop4 h
    have h3 : i + 3 < bs.size := by omega
    have hx := UInt8.toNat_lt x
    have hy := UInt8.toNat_lt y
    have hz := UInt8.toNat_lt z
    have b0 := getB (by omega) e0
    have b1 := getB (by omega) e1
    have b2 := getB (by omega) e2
    have b3 := getB (by omega) e3
    have d0 : (dec bs[i]).toNat = x.toNat / 4 := by rw [b0]; exact dec_sym (by omega)
    have d1 : (dec bs[i+1]).toNat = x.toNat % 4 * 16 + y.toNat / 16 := by
      rw [b1]; exact dec_sym (by omega)
    have d2 : (dec bs[i+2]).toNat = y.toNat % 16 * 4 + z.toNat / 64 := by
      rw [b2]; exact dec_sym (by omega)
    have d3 : (dec bs[i+3]).toNat = z.toNat % 64 := by rw [b3]; exact dec_sym (by omega)
    have n0 : ¬ bs[i] = 10 := by rw [b0]; exact sym_ne10 (by omega)
    have n2 : ¬ bs[i+2] = 61 := by rw [b2]; exact sym_ne61 (by omega)
    have n3 : ¬ bs[i+3] = 61 := by rw [b3]; exact sym_ne61 (by omega)
    have c1 : dec bs[i] < 64 := by simp [UInt8.lt_iff_toNat_lt, d0]; omega
    have c2 : dec bs[i+1] < 64 := by simp [UInt8.lt_iff_toNat_lt, d1]; omega
    have c3 : dec bs[i+2] < 64 := by simp [UInt8.lt_iff_toNat_lt, d2]; omega
    have c4 : dec bs[i+3] < 64 := by simp [UInt8.lt_iff_toNat_lt, d3]; omega
    have ex : dec bs[i] * 4 + dec bs[i+1] / 16 = x := by
      rw [← UInt8.toNat_inj]; simp [d0, d1]; omega
    have ey : dec bs[i+1] * 16 + dec bs[i+2] / 4 = y := by
      rw [← UInt8.toNat_inj]; simp [d1, d2]; omega
    have ez : dec bs[i+2] * 64 + dec bs[i+3] = z := by
      rw [← UInt8.toNat_inj]; simp [d2, d3]; omega
    rw [go]
    simp only [show i < bs.size by omega, h3, n0, n2, n3, c1, c2, c3, c4, ex, ey, ez, dite_true,
      ite_true, ite_false, and_self]
    obtain ⟨w, hw, hw2⟩ := ih (i + 4) (((out.push x).push y).push z) rest h
    refine ⟨w, ?_, ?_⟩
    · rw [hw]; simp only [enc, List.length_cons]; congr 2; omega
    · rw [hw2]; simp [ByteArray.data_push]


theorem drop_eq1 (bs : ByteArray) (i : Nat) (h : i < bs.size) :
    bs.data.toList.drop i = bs[i] :: bs.data.toList.drop (i+1) := by
  rw [List.drop_eq_getElem_cons (by simp [ByteArray.size_data]; exact h), getElem_eq]

theorem drop_eq4 (bs : ByteArray) (i : Nat) (h : i + 3 < bs.size) :
    bs.data.toList.drop i = bs[i] :: bs[i+1] :: bs[i+2] :: bs[i+3] :: bs.data.toList.drop (i+4) := by
  rw [drop_eq1 bs i (by omega), drop_eq1 bs (i+1) (by omega), drop_eq1 bs (i+2) (by omega),
    drop_eq1 bs (i+3) (by omega)]

theorem go_sound (bs : ByteArray) (k : Nat) : ∀ (i : Nat) (out v : ByteArray) (n : Nat),
    bs.size - i = k → go bs i out = some (v, n) →
    ∃ l, v.data.toList = out.data.toList ++ l ∧
      bs.data.toList.drop i = enc l ++ 10 :: bs.data.toList.drop n := by
  induction k using Nat.strongRecOn with
  | _ k ih =>
  intro i out v n hk h
  rw [go] at h
  by_cases h0 : i < bs.size
  case neg => simp [h0] at h
  simp only [h0, ↓reduceDIte] at h
  by_cases hb0 : bs[i] = 10
  · simp only [hb0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], by simp, by rw [drop_eq1 bs i h0, hb0]; rfl⟩
  simp only [hb0, ↓reduceIte] at h
  by_cases h3 : i + 3 < bs.size
  case neg => simp [h3] at h
  simp only [h3, ↓reduceDIte] at h
  by_cases hab : dec bs[i] < 64 ∧ dec bs[i+1] < 64
  case neg => simp only [hab, ↓reduceIte] at h; cases h
  simp only [hab] at h
  obtain ⟨ha, hb⟩ := hab
  replace ha : (dec bs[i]).toNat < 64 := by simpa [UInt8.lt_iff_toNat_lt] using ha
  replace hb : (dec bs[i+1]).toNat < 64 := by simpa [UInt8.lt_iff_toNat_lt] using hb
  have sa := sym_dec _ ha
  have sb := sym_dec _ hb
  have e0 : ∀ y : UInt8, sym ((dec bs[i] * 4 + dec bs[i+1] / 16).toNat / 4) = bs[i] := by
    intro _; refine Eq.trans ?_ sa; congr 1; simp; omega
  by_cases hc2 : bs[i+2] = 61
  · simp only [hc2, ↓reduceIte] at h
    by_cases h4 : i + 4 < bs.size
    case neg => simp [h4] at h
    simp only [h4, ↓reduceDIte] at h
    by_cases hc : bs[i+3] = 61 ∧ dec bs[i+1] % 16 = 0 ∧ bs[i+4] = 10
    case neg => simp only [hc, ↓reduceIte] at h; cases h
    simp only [hc] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hc3, hbm, hb4⟩ := hc
    refine ⟨[dec bs[i] * 4 + dec bs[i+1] / 16], by simp [ByteArray.data_push], ?_⟩
    rw [drop_eq4 bs i h3, drop_eq1 bs (i+4) h4]
    have hbm' : (dec bs[i+1]).toNat % 16 = 0 := by
      rw [← UInt8.toNat_inj] at hbm; simpa using hbm
    have e1 : sym ((dec bs[i] * 4 + dec bs[i+1] / 16).toNat % 4 * 16) = bs[i+1] := by
      refine Eq.trans ?_ sb; congr 1; simp; omega
    simp only [enc, e0 0, e1, hc2, hc3, hb4, pad, List.cons_append, List.nil_append]
  simp only [hc2, ↓reduceIte] at h
  by_cases hc : dec bs[i+2] < 64
  case neg => simp only [hc, ↓reduceIte] at h; cases h
  simp only [hc, ↓reduceIte] at h
  replace hc : (dec bs[i+2]).toNat < 64 := by simpa [UInt8.lt_iff_toNat_lt] using hc
  have sc := sym_dec _ hc
  have e1 : sym ((dec bs[i] * 4 + dec bs[i+1] / 16).toNat % 4 * 16 +
      (dec bs[i+1] * 16 + dec bs[i+2] / 4).toNat / 16) = bs[i+1] := by
    refine Eq.trans ?_ sb; congr 1; simp; omega
  by_cases hc3 : bs[i+3] = 61
  · simp only [hc3, ↓reduceIte] at h
    by_cases h4 : i + 4 < bs.size
    case neg => simp [h4] at h
    simp only [h4, ↓reduceDIte] at h
    by_cases hcc : dec bs[i+2] % 4 = 0 ∧ bs[i+4] = 10
    case neg => simp only [hcc, ↓reduceIte] at h; cases h
    simp only [hcc] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hcm, hb4⟩ := hcc
    refine ⟨[dec bs[i] * 4 + dec bs[i+1] / 16, dec bs[i+1] * 16 + dec bs[i+2] / 4],
      by simp [ByteArray.data_push], ?_⟩
    rw [drop_eq4 bs i h3, drop_eq1 bs (i+4) h4]
    have hcm' : (dec bs[i+2]).toNat % 4 = 0 := by
      rw [← UInt8.toNat_inj] at hcm; simpa using hcm
    have e2 : sym ((dec bs[i+1] * 16 + dec bs[i+2] / 4).toNat % 16 * 4) = bs[i+2] := by
      refine Eq.trans ?_ sc; congr 1; simp; omega
    simp only [enc, e0 0, e1, e2, hc3, hb4, pad, List.cons_append, List.nil_append]
  simp only [hc3, ↓reduceIte] at h
  by_cases hd : dec bs[i+3] < 64
  case neg => simp only [hd, ↓reduceIte] at h; cases h
  simp only [hd, ↓reduceIte] at h
  replace hd : (dec bs[i+3]).toNat < 64 := by simpa [UInt8.lt_iff_toNat_lt] using hd
  have sd := sym_dec _ hd
  obtain ⟨l, hl1, hl2⟩ := ih (bs.size - (i+4)) (by omega) (i+4) _ v n rfl h
  refine ⟨(dec bs[i] * 4 + dec bs[i+1] / 16) :: (dec bs[i+1] * 16 + dec bs[i+2] / 4) ::
    (dec bs[i+2] * 64 + dec bs[i+3]) :: l, ?_, ?_⟩
  · rw [hl1]; simp [ByteArray.data_push]
  · rw [drop_eq4 bs i h3, hl2]
    have e2 : sym ((dec bs[i+1] * 16 + dec bs[i+2] / 4).toNat % 16 * 4 +
        (dec bs[i+2] * 64 + dec bs[i+3]).toNat / 64) = bs[i+2] := by
      refine Eq.trans ?_ sc; congr 1; simp; omega
    have e3 : sym ((dec bs[i+2] * 64 + dec bs[i+3]).toNat % 64) = bs[i+3] := by
      refine Eq.trans ?_ sd; congr 1; simp; omega
    simp only [enc, e0 0, e1, e2, e3, List.cons_append]

theorem toList_inj {v w : ByteArray} (h : v.data.toList = w.data.toList) : v = w := by
  cases v; cases w
  simp only [ByteArray.mk.injEq]
  exact Array.toList_inj.mp h

theorem parse_sound {bs : ByteArray} {v : T} {n : Nat}
    (h : parse bs = some (v, n)) : Valid v ∧ bs.toList = encode v ++ bs.toList.drop n := by
  refine ⟨trivial, ?_⟩
  obtain ⟨l, h1, h2⟩ := go_sound bs _ 0 _ v n rfl h
  have e1 : (ByteArray.emptyWithCapacity (bs.size / 4 * 3 + 3)).data.toList = [] := rfl
  rw [e1, List.nil_append] at h1
  rw [List.drop_zero] at h2
  rw [toList_eq, encode, Bench.Base64Line.encode, toList_eq v, h1]
  conv => lhs; rw [h2]
  simp

theorem parse_complete {v : T} (bs : ByteArray) (rest : List UInt8) (hv : Valid v)
    (he : bs.toList = encode v ++ rest) : parse bs = some (v, (encode v).length) := by
  rw [toList_eq] at he
  have h : bs.data.toList.drop 0 = enc v.toList ++ 10 :: rest := by
    rw [List.drop_zero, he]; simp [encode, Bench.Base64Line.encode]
  obtain ⟨w, hw1, hw2⟩ := go_complete bs v.toList 0
    (ByteArray.emptyWithCapacity (bs.size / 4 * 3 + 3)) rest h
  have : w = v := by
    apply toList_inj
    rw [hw2, toList_eq]; rfl
  subst this
  simp only [parse, hw1, encode, Bench.Base64Line.encode, List.length_append, List.length_singleton,
    Nat.zero_add]

end Submission.Base64Fast
