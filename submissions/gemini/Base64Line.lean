import Bench.Spec.Base64Line

namespace Submission.Base64Line
open Bench.Base64Line

private def unsym (x : UInt8) : Option Nat :=
  let n := x.toNat
  if 65 ≤ n ∧ n ≤ 90 then some (n - 65)
  else if 97 ≤ n ∧ n ≤ 122 then some (n - 71)
  else if 48 ≤ n ∧ n ≤ 57 then some (n + 4)
  else if n = 43 then some 62
  else if n = 47 then some 63
  else none

private def parseLoop (inp : List UInt8) (acc : List UInt8) : Option (T × List UInt8) :=
  match inp with
  | [] => none
  | c0 :: rest0 =>
    if c0 = 10 then
      some (acc.reverse, rest0)
    else
      match rest0 with
      | c1 :: c2 :: c3 :: rest =>
        if c3 = 61 then
          match rest with
          | r0 :: tail =>
            if r0 = 10 then
              if c2 = 61 then
                match unsym c0, unsym c1 with
                | some v0, some v1 =>
                  if v1 % 16 = 0 then
                    let a := UInt8.ofNat (v0 * 4 + v1 / 16)
                    some ((a :: acc).reverse, tail)
                  else none
                | _, _ => none
              else
                match unsym c0, unsym c1, unsym c2 with
                | some v0, some v1, some v2 =>
                  if v2 % 4 = 0 then
                    let a := UInt8.ofNat (v0 * 4 + v1 / 16)
                    let b := UInt8.ofNat ((v1 % 16) * 16 + v2 / 4)
                    some ((b :: a :: acc).reverse, tail)
                  else none
                | _, _, _ => none
            else none
          | [] => none
        else
          match unsym c0, unsym c1, unsym c2, unsym c3 with
          | some v0, some v1, some v2, some v3 =>
            let a := UInt8.ofNat (v0 * 4 + v1 / 16)
            let b := UInt8.ofNat ((v1 % 16) * 16 + v2 / 4)
            let c := UInt8.ofNat ((v2 % 4) * 64 + v3)
            parseLoop rest (c :: b :: a :: acc)
          | _, _, _, _ => none
      | _ => none

def parse : List UInt8 → Option (T × List UInt8) :=
  fun inp => parseLoop inp []

private theorem uint8_eq {a b : UInt8} (h : a.toNat = b.toNat) : a = b := by
  rw [← UInt8.ofNat_toNat (x := a), ← UInt8.ofNat_toNat (x := b), h]

private theorem toNat_ofNat_lt {n : Nat} (hn : n < 256) : (UInt8.ofNat n).toNat = n := by
  simp only [UInt8.ofNat, UInt8.toNat, BitVec.toNat_ofNat]
  omega

private theorem sym_toNat {i : Nat} (hi : i < 64) :
    (sym i).toNat =
      if i < 26 then 65 + i
      else if i < 52 then 71 + i
      else if i < 62 then i - 4
      else if i = 62 then 43
      else 47 := by
  unfold sym
  by_cases h1 : i < 26
  · simp only [h1, ite_true]; exact toNat_ofNat_lt (by omega)
  · by_cases h2 : i < 52
    · simp only [h1, h2, ite_false, ite_true]; exact toNat_ofNat_lt (by omega)
    · by_cases h3 : i < 62
      · simp only [h1, h2, h3, ite_false, ite_true]; exact toNat_ofNat_lt (by omega)
      · by_cases h4 : i = 62
        · subst h4; rfl
        · simp only [h1, h2, h3, h4, ite_false]; rfl

private theorem unsym_sym {i : Nat} (hi : i < 64) : unsym (sym i) = some i := by
  unfold unsym
  dsimp only
  rw [sym_toNat hi]
  by_cases h1 : i < 26
  · rw [ite_eq_left h1, ite_eq_left (by omega)]
    congr 1; omega
  · by_cases h2 : i < 52
    · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right (by omega), ite_eq_left (by omega)]
      congr 1; omega
    · by_cases h3 : i < 62
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_left (by omega)]
        congr 1; omega
      · by_cases h4 : i = 62
        · subst h4; rfl
        · have h5 : i = 63 := by omega
          subst h5; rfl

private theorem sym_ne_lf {i : Nat} (hi : i < 64) : sym i ≠ 10 := by
  intro h
  have h1 : (sym i).toNat = 10 := congrArg UInt8.toNat h
  rw [sym_toNat hi] at h1
  by_cases c1 : i < 26
  · rw [ite_eq_left c1] at h1; omega
  · by_cases c2 : i < 52
    · rw [ite_eq_right c1, ite_eq_left c2] at h1; omega
    · by_cases c3 : i < 62
      · rw [ite_eq_right c1, ite_eq_right c2, ite_eq_left c3] at h1; omega
      · by_cases c4 : i = 62
        · rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_left c4] at h1; omega
        · rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_right c4] at h1; omega

private theorem sym_ne_pad {i : Nat} (hi : i < 64) : sym i ≠ 61 := by
  intro h
  have h1 : (sym i).toNat = 61 := congrArg UInt8.toNat h
  rw [sym_toNat hi] at h1
  by_cases c1 : i < 26
  · rw [ite_eq_left c1] at h1; omega
  · by_cases c2 : i < 52
    · rw [ite_eq_right c1, ite_eq_left c2] at h1; omega
    · by_cases c3 : i < 62
      · rw [ite_eq_right c1, ite_eq_right c2, ite_eq_left c3] at h1; omega
      · by_cases c4 : i = 62
        · rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_left c4] at h1; omega
        · rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_right c4] at h1; omega

private theorem unsym_sound {x : UInt8} {i : Nat} (h : unsym x = some i) :
    i < 64 ∧ sym i = x := by
  unfold unsym at h
  dsimp only at h
  have hx : x.toNat < 256 := x.toNat_lt
  split at h
  · injection h with h; subst h
    refine ⟨by omega, ?_⟩
    apply uint8_eq
    rw [sym_toNat (by omega)]
    split <;> omega
  · split at h
    · injection h with h; subst h
      refine ⟨by omega, ?_⟩
      apply uint8_eq
      rw [sym_toNat (by omega)]
      split
      · omega
      · split <;> omega
    · split at h
      · injection h with h; subst h
        refine ⟨by omega, ?_⟩
        apply uint8_eq
        rw [sym_toNat (by omega)]
        split
        · omega
        · split
          · omega
          · split <;> omega
      · split at h
        · injection h with h; subst h
          refine ⟨by omega, ?_⟩
          apply uint8_eq
          rw [sym_toNat (by omega)]
          simp; omega
        · split at h
          · injection h with h; subst h
            refine ⟨by omega, ?_⟩
            apply uint8_eq
            rw [sym_toNat (by omega)]
            simp; omega
          · cases h

private theorem parseLoop_acc (inp acc : List UInt8) :
    parseLoop inp acc = (parseLoop inp []).map (fun p => (acc.reverse ++ p.1, p.2)) := by
  match inp with
  | [] => rfl
  | c0 :: rest0 =>
    unfold parseLoop
    split
    · simp
    · match rest0 with
      | c1 :: c2 :: c3 :: rest =>
        dsimp only
        split
        · match rest with
          | [] => rfl
          | r0 :: tail =>
            dsimp only
            split
            · split
              · cases unsym c0 <;> cases unsym c1 <;> dsimp only
                all_goals try rfl
                split <;> simp [List.reverse_cons]
              · cases unsym c0 <;> cases unsym c1 <;> cases unsym c2 <;> dsimp only
                all_goals try rfl
                split <;> simp [List.reverse_cons, List.append_assoc]
            · rfl
        · cases unsym c0 <;> cases unsym c1 <;> cases unsym c2 <;> cases unsym c3 <;> dsimp only
          all_goals try rfl
          rw [parseLoop_acc rest (_ :: _ :: _ :: acc), parseLoop_acc rest [_, _, _]]
          cases parseLoop rest [] with
          | none => rfl
          | some p =>
            simp [List.reverse_cons, List.append_assoc]
      | [] => rfl
      | [_] => rfl
      | [_, _] => rfl

private theorem parseLoop_sound (inp : List UInt8) :
    ∀ {rest : List UInt8} {v : T},
      parseLoop inp [] = some (v, rest) → inp = encode v ++ rest := by
  match inp with
  | [] =>
    intro _ _ h; cases h
  | c0 :: rest0 =>
    intro rest' v h
    unfold parseLoop at h
    split at h
    · rename_i hc0
      subst hc0
      injection h with hp
      injection hp with hv hr
      subst hv hr
      simp [encode, enc]
    · match rest0 with
      | [] => cases h
      | [_] => cases h
      | [_, _] => cases h
      | c1 :: c2 :: c3 :: rest =>
        dsimp only at h
        split at h
        · rename_i hc3
          subst hc3
          match rest with
          | [] => cases h
          | r0 :: tail =>
            dsimp only at h
            split at h
            · rename_i hr0
              subst hr0
              split at h
              · rename_i hc2
                subst hc2
                cases hu0 : unsym c0 with
                | none => simp [hu0] at h
                | some v0 =>
                  cases hu1 : unsym c1 with
                  | none => simp [hu0, hu1] at h
                  | some v1 =>
                    simp only [hu0, hu1] at h
                    split at h
                    · rename_i hmod
                      injection h with hp
                      injection hp with hv hr
                      subst hv hr
                      have ⟨hv0, hs0⟩ := unsym_sound hu0
                      have ⟨hv1, hs1⟩ := unsym_sound hu1
                      have ha : (UInt8.ofNat (v0 * 4 + v1 / 16)).toNat = v0 * 4 + v1 / 16 := by
                        rw [toNat_ofNat_lt (by omega)]
                      simp only [encode, enc, pad, List.reverse_cons, List.reverse_nil,
                        List.nil_append, List.cons_append]
                      rw [ha]
                      have h1 : (v0 * 4 + v1 / 16) / 4 = v0 := by omega
                      have h2 : (v0 * 4 + v1 / 16) % 4 * 16 = v1 := by omega
                      rw [h1, h2, hs0, hs1]
                    · cases h
              · cases hu0 : unsym c0 with
                | none => simp [hu0] at h
                | some v0 =>
                  cases hu1 : unsym c1 with
                  | none => simp [hu0, hu1] at h
                  | some v1 =>
                    cases hu2 : unsym c2 with
                    | none => simp [hu0, hu1, hu2] at h
                    | some v2 =>
                      simp only [hu0, hu1, hu2] at h
                      split at h
                      · rename_i hmod
                        injection h with hp
                        injection hp with hv hr
                        subst hv hr
                        have ⟨hv0, hs0⟩ := unsym_sound hu0
                        have ⟨hv1, hs1⟩ := unsym_sound hu1
                        have ⟨hv2, hs2⟩ := unsym_sound hu2
                        have ha : (UInt8.ofNat (v0 * 4 + v1 / 16)).toNat = v0 * 4 + v1 / 16 := by
                          rw [toNat_ofNat_lt (by omega)]
                        have hb : (UInt8.ofNat ((v1 % 16) * 16 + v2 / 4)).toNat = (v1 % 16) * 16 + v2 / 4 := by
                          rw [toNat_ofNat_lt (by omega)]
                        simp only [encode, enc, pad, List.reverse_cons, List.reverse_nil,
                          List.nil_append, List.cons_append]
                        rw [ha, hb]
                        have h1 : (v0 * 4 + v1 / 16) / 4 = v0 := by omega
                        have h2 : (v0 * 4 + v1 / 16) % 4 * 16 + ((v1 % 16) * 16 + v2 / 4) / 16 = v1 := by omega
                        have h3 : ((v1 % 16) * 16 + v2 / 4) % 16 * 4 = v2 := by omega
                        rw [h1, h2, h3, hs0, hs1, hs2]
                      · cases h
            · cases h
        · cases hu0 : unsym c0 with
          | none => simp [hu0] at h
          | some v0 =>
            cases hu1 : unsym c1 with
            | none => simp [hu0, hu1] at h
            | some v1 =>
              cases hu2 : unsym c2 with
              | none => simp [hu0, hu1, hu2] at h
              | some v2 =>
                cases hu3 : unsym c3 with
                | none => simp [hu0, hu1, hu2, hu3] at h
                | some v3 =>
                  simp only [hu0, hu1, hu2, hu3] at h
                  rw [parseLoop_acc] at h
                  cases hrec : parseLoop rest [] with
                  | none => simp [hrec] at h
                  | some p =>
                    simp only [hrec, Option.map_some, List.reverse_cons, List.reverse_nil,
                      List.nil_append, List.cons_append] at h
                    injection h with hp
                    injection hp with hv hr
                    subst hv hr
                    have ih := parseLoop_sound rest hrec
                    have ⟨hv0, hs0⟩ := unsym_sound hu0
                    have ⟨hv1, hs1⟩ := unsym_sound hu1
                    have ⟨hv2, hs2⟩ := unsym_sound hu2
                    have ⟨hv3, hs3⟩ := unsym_sound hu3
                    have ha : (UInt8.ofNat (v0 * 4 + v1 / 16)).toNat = v0 * 4 + v1 / 16 := by
                      rw [toNat_ofNat_lt (by omega)]
                    have hb : (UInt8.ofNat ((v1 % 16) * 16 + v2 / 4)).toNat = (v1 % 16) * 16 + v2 / 4 := by
                      rw [toNat_ofNat_lt (by omega)]
                    have hc : (UInt8.ofNat ((v2 % 4) * 64 + v3)).toNat = (v2 % 4) * 64 + v3 := by
                      rw [toNat_ofNat_lt (by omega)]
                    simp only [encode, enc, List.cons_append]
                    rw [ha, hb, hc]
                    have h1 : (v0 * 4 + v1 / 16) / 4 = v0 := by omega
                    have h2 : (v0 * 4 + v1 / 16) % 4 * 16 + ((v1 % 16) * 16 + v2 / 4) / 16 = v1 := by omega
                    have h3 : ((v1 % 16) * 16 + v2 / 4) % 16 * 4 + ((v2 % 4) * 64 + v3) / 64 = v2 := by omega
                    have h4 : ((v2 % 4) * 64 + v3) % 64 = v3 := by omega
                    rw [h1, h2, h3, h4, hs0, hs1, hs2, hs3]
                    simp only [encode] at ih
                    rw [← ih]

theorem parse_sound {inp rest : List UInt8} {v : T}
    (h : parse inp = some (v, rest)) : Valid v ∧ inp = encode v ++ rest :=
  ⟨trivial, parseLoop_sound inp h⟩

private theorem parseLoop_complete (v rest : List UInt8) :
    parseLoop (encode v ++ rest) [] = some (v, rest) := by
  match v with
  | [] =>
    simp only [encode, enc, List.nil_append, List.cons_append]
    unfold parseLoop
    simp only [ite_true, List.reverse_nil]
  | [a] =>
    have ha : a.toNat < 256 := a.toNat_lt
    have h0 : a.toNat / 4 < 64 := by omega
    have h1 : a.toNat % 4 * 16 < 64 := by omega
    have hne : sym (a.toNat / 4) ≠ 10 := sym_ne_lf h0
    simp only [encode, enc, pad, List.cons_append, List.nil_append]
    unfold parseLoop
    simp only [hne, ite_false, ite_true, unsym_sym h0, unsym_sym h1]
    have hmod : a.toNat % 4 * 16 % 16 = 0 := by omega
    have hrec : UInt8.ofNat (a.toNat / 4 * 4 + a.toNat % 4 * 16 / 16) = a := by
      apply uint8_eq
      rw [toNat_ofNat_lt (by omega)]; omega
    simp only [hmod, ite_true, hrec, List.reverse_cons, List.reverse_nil, List.nil_append]
  | [a, b] =>
    have ha : a.toNat < 256 := a.toNat_lt
    have hb : b.toNat < 256 := b.toNat_lt
    have h0 : a.toNat / 4 < 64 := by omega
    have h1 : a.toNat % 4 * 16 + b.toNat / 16 < 64 := by omega
    have h2 : b.toNat % 16 * 4 < 64 := by omega
    have hne : sym (a.toNat / 4) ≠ 10 := sym_ne_lf h0
    have hne2 : sym (b.toNat % 16 * 4) ≠ 61 := sym_ne_pad h2
    simp only [encode, enc, pad, List.cons_append, List.nil_append]
    unfold parseLoop
    simp only [hne, hne2, ite_false, ite_true, unsym_sym h0, unsym_sym h1, unsym_sym h2]
    have hmod : b.toNat % 16 * 4 % 4 = 0 := by omega
    have ha' : UInt8.ofNat (a.toNat / 4 * 4 + (a.toNat % 4 * 16 + b.toNat / 16) / 16) = a := by
      apply uint8_eq
      rw [toNat_ofNat_lt (by omega)]; omega
    have hb' : UInt8.ofNat ((a.toNat % 4 * 16 + b.toNat / 16) % 16 * 16 + b.toNat % 16 * 4 / 4) = b := by
      apply uint8_eq
      rw [toNat_ofNat_lt (by omega)]; omega
    simp only [hmod, ite_true, ha', hb', List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append]
  | a :: b :: c :: vs =>
    have ha : a.toNat < 256 := a.toNat_lt
    have hb : b.toNat < 256 := b.toNat_lt
    have hc : c.toNat < 256 := c.toNat_lt
    have h0 : a.toNat / 4 < 64 := by omega
    have h1 : a.toNat % 4 * 16 + b.toNat / 16 < 64 := by omega
    have h2 : b.toNat % 16 * 4 + c.toNat / 64 < 64 := by omega
    have h3 : c.toNat % 64 < 64 := by omega
    have hne : sym (a.toNat / 4) ≠ 10 := sym_ne_lf h0
    have hne3 : sym (c.toNat % 64) ≠ 61 := sym_ne_pad h3
    simp only [encode, enc, List.cons_append]
    unfold parseLoop
    simp only [hne, hne3, ite_false, unsym_sym h0, unsym_sym h1, unsym_sym h2, unsym_sym h3]
    have ha' : UInt8.ofNat (a.toNat / 4 * 4 + (a.toNat % 4 * 16 + b.toNat / 16) / 16) = a := by
      apply uint8_eq
      rw [toNat_ofNat_lt (by omega)]; omega
    have hb' : UInt8.ofNat ((a.toNat % 4 * 16 + b.toNat / 16) % 16 * 16 + (b.toNat % 16 * 4 + c.toNat / 64) / 4) = b := by
      apply uint8_eq
      rw [toNat_ofNat_lt (by omega)]; omega
    have hc' : UInt8.ofNat ((b.toNat % 16 * 4 + c.toNat / 64) % 4 * 64 + c.toNat % 64) = c := by
      apply uint8_eq
      rw [toNat_ofNat_lt (by omega)]; omega
    rw [ha', hb', hc', parseLoop_acc]
    have ih := parseLoop_complete vs rest
    simp only [encode] at ih
    rw [ih]
    rfl

theorem parse_complete {v : T} (rest : List UInt8) (hv : Valid v) :
    parse (encode v ++ rest) = some (v, rest) := by
  let _ := hv
  exact parseLoop_complete v rest

end Submission.Base64Line
