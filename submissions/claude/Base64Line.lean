import Bench.Spec.Base64Line

namespace Submission.Base64Line
open Bench.Base64Line

def unsymN (n : Nat) : Option Nat :=
  if 65 ≤ n ∧ n ≤ 90 then some (n - 65)
  else if 97 ≤ n ∧ n ≤ 122 then some (n - 71)
  else if 48 ≤ n ∧ n ≤ 57 then some (n + 4)
  else if n = 43 then some 62
  else if n = 47 then some 63
  else none

def unsym (c : UInt8) : Option Nat := unsymN c.toNat

theorem sym_toNat (i : Nat) (hi : i < 64) :
    (sym i).toNat = (if i < 26 then 65 + i else if i < 52 then 71 + i
      else if i < 62 then i - 4 else if i = 62 then 43 else 47) := by
  unfold sym
  split
  · simp; omega
  split
  · simp; omega
  split
  · simp; omega
  split
  · rfl
  · rfl

theorem unsym_sym (i : Nat) (hi : i < 64) : unsym (sym i) = some i := by
  unfold unsym unsymN
  rw [sym_toNat i hi]
  repeat' split
  all_goals simp_all
  all_goals omega

theorem unsym_some {c : UInt8} {i : Nat} (h : unsym c = some i) : i < 64 ∧ sym i = c := by
  unfold unsym unsymN at h
  have hc := c.toNat_lt
  have key : i < 64 ∧ (sym i).toNat = c.toNat := by
    repeat' split at h
    all_goals (try cases h)
    all_goals refine ⟨by omega, ?_⟩
    all_goals rw [sym_toNat _ (by omega)]
    all_goals (repeat' split)
    all_goals omega
  exact ⟨key.1, UInt8.toNat_inj.mp key.2⟩

theorem sym_ne_pad (i : Nat) (hi : i < 64) : sym i ≠ pad := by
  intro h
  have := congrArg UInt8.toNat h
  rw [sym_toNat i hi] at this
  simp [pad] at this
  repeat' split at this
  all_goals omega

theorem sym_ne_nl (i : Nat) (hi : i < 64) : sym i ≠ 10 := by
  intro h
  have := congrArg UInt8.toNat h
  rw [sym_toNat i hi] at this
  simp at this
  repeat' split at this
  all_goals omega

def go : List UInt8 → Option (List UInt8 × List UInt8)
  | [] => none
  | c1 :: cs =>
    if c1 = 10 then some ([], cs) else
    match cs with
    | c2 :: c3 :: c4 :: rest =>
      match unsym c1, unsym c2 with
      | some d1, some d2 =>
        if c3 = pad then
          if c4 = pad ∧ d2 % 16 = 0 then
            match rest with
            | r0 :: r => if r0 = 10 then some ([UInt8.ofNat (d1 * 4 + d2 / 16)], r) else none
            | [] => none
          else none
        else
          match unsym c3 with
          | none => none
          | some d3 =>
            if c4 = pad then
              if d3 % 4 = 0 then
                match rest with
                | r0 :: r =>
                  if r0 = 10 then
                    some ([UInt8.ofNat (d1 * 4 + d2 / 16), UInt8.ofNat (d2 % 16 * 16 + d3 / 4)], r)
                  else none
                | [] => none
              else none
            else
              match unsym c4 with
              | none => none
              | some d4 =>
                match go rest with
                | none => none
                | some (out, r) =>
                  some (UInt8.ofNat (d1 * 4 + d2 / 16) :: UInt8.ofNat (d2 % 16 * 16 + d3 / 4) ::
                    UInt8.ofNat (d3 % 4 * 64 + d4) :: out, r)
      | _, _ => none
    | _ => none

def parse (inp : List UInt8) : Option (T × List UInt8) := go inp

theorem ofNat_toNat_lt {x : Nat} (hx : x < 256) : (UInt8.ofNat x).toNat = x := by
  simp; omega

theorem go_sound : ∀ (inp out r : List UInt8), go inp = some (out, r) → inp = enc out ++ 10 :: r
  | [], out, r, h => by simp [go] at h
  | [c1], out, r, h => by
    simp only [go] at h
    split at h
    · cases h; simp_all [enc]
    · simp at h
  | [c1, c2], out, r, h => by
    simp only [go] at h
    split at h
    · cases h; simp_all [enc]
    · simp at h
  | [c1, c2, c3], out, r, h => by
    simp only [go] at h
    split at h
    · cases h; simp_all [enc]
    · simp at h
  | c1 :: c2 :: c3 :: c4 :: rest, out, r, h => by
    have ih := go_sound rest
    simp only [go] at h
    split at h
    · cases h; simp_all [enc]
    split at h
    rename_i d1 d2 h1 h2
    obtain ⟨hd1, s1⟩ := unsym_some h1
    obtain ⟨hd2, s2⟩ := unsym_some h2
    split at h
    · split at h
      · rename_i hp hp4
        obtain ⟨hp4, hm⟩ := hp4
        split at h
        · split at h
          · cases h
            rename_i hr
            subst hr
            have e1 := ofNat_toNat_lt (x := d1 * 4 + d2 / 16) (by omega)
            simp only [enc, e1]
            have a1 : (d1 * 4 + d2 / 16) / 4 = d1 := by omega
            have a2 : (d1 * 4 + d2 / 16) % 4 * 16 = d2 := by omega
            rw [a1, a2, s1, s2, hp, hp4]
            rfl
          · simp at h
        · simp at h
      · simp at h
    · split at h
      · simp at h
      rename_i hp d3 h3
      obtain ⟨hd3, s3⟩ := unsym_some h3
      split at h
      · split at h
        · split at h
          · split at h
            · cases h
              rename_i hm hp4 _ _ _ hr
              subst hr
              have e1 := ofNat_toNat_lt (x := d1 * 4 + d2 / 16) (by omega)
              have e2 := ofNat_toNat_lt (x := d2 % 16 * 16 + d3 / 4) (by omega)
              simp only [enc, e1, e2]
              have a1 : (d1 * 4 + d2 / 16) / 4 = d1 := by omega
              have a2 : (d1 * 4 + d2 / 16) % 4 * 16 + (d2 % 16 * 16 + d3 / 4) / 16 = d2 := by
                omega
              have a3 : (d2 % 16 * 16 + d3 / 4) % 16 * 4 = d3 := by omega
              rw [a1, a2, a3, s1, s2, s3, hp4]
              rfl
            · simp at h
          · simp at h
        · simp at h
      · split at h
        · simp at h
        rename_i hp4 d4 h4
        obtain ⟨hd4, s4⟩ := unsym_some h4
        split at h
        · simp at h
        rename_i out' r' hg
        cases h
        have e1 := ofNat_toNat_lt (x := d1 * 4 + d2 / 16) (by omega)
        have e2 := ofNat_toNat_lt (x := d2 % 16 * 16 + d3 / 4) (by omega)
        have e3 := ofNat_toNat_lt (x := d3 % 4 * 64 + d4) (by omega)
        simp only [enc, e1, e2, e3]
        have a1 : (d1 * 4 + d2 / 16) / 4 = d1 := by omega
        have a2 : (d1 * 4 + d2 / 16) % 4 * 16 + (d2 % 16 * 16 + d3 / 4) / 16 = d2 := by
          omega
        have a3 : (d2 % 16 * 16 + d3 / 4) % 16 * 4 + (d3 % 4 * 64 + d4) / 64 = d3 := by omega
        have a4 : (d3 % 4 * 64 + d4) % 64 = d4 := by omega
        rw [a1, a2, a3, a4, s1, s2, s3, s4, ih _ _ hg]
        rfl
    · simp at h

theorem parse_sound {inp rest : List UInt8} {v : T}
    (h : parse inp = some (v, rest)) : Valid v ∧ inp = encode v ++ rest := by
  refine ⟨trivial, ?_⟩
  rw [go_sound inp v rest h]
  simp [encode]

theorem ite_ne {α : Type} {p : Prop} [Decidable p] (h : ¬p) (a b : α) :
    (if p then a else b) = b := by simp [h]

theorem byte_eq {x : Nat} {a : UInt8} (hx : x = a.toNat) : UInt8.ofNat x = a := by
  subst hx; simp

theorem go_complete : ∀ (v rest : List UInt8), go (enc v ++ 10 :: rest) = some (v, rest)
  | [], rest => by
    show go (10 :: rest) = _
    rw [go.eq_def]; simp
  | [a], rest => by
    have ha := a.toNat_lt
    have u1 := unsym_sym (a.toNat / 4) (by omega)
    have u2 := unsym_sym (a.toNat % 4 * 16) (by omega)
    have n1 := sym_ne_nl (a.toNat / 4) (by omega)
    have p2 := sym_ne_pad (a.toNat % 4 * 16) (by omega)
    have m : a.toNat % 4 * 16 % 16 = 0 := by omega
    have hv : UInt8.ofNat (a.toNat / 4 * 4 + a.toNat % 4 * 16 / 16) = a := byte_eq (by omega)
    simp only [enc, List.cons_append, List.nil_append, go, ite_ne n1, u1, u2, m, hv,
      ite_true, and_self]
  | [a, b], rest => by
    have ha := a.toNat_lt
    have hb := b.toNat_lt
    have u1 := unsym_sym (a.toNat / 4) (by omega)
    have u2 := unsym_sym (a.toNat % 4 * 16 + b.toNat / 16) (by omega)
    have u3 := unsym_sym (b.toNat % 16 * 4) (by omega)
    have n1 := sym_ne_nl (a.toNat / 4) (by omega)
    have p3 := sym_ne_pad (b.toNat % 16 * 4) (by omega)
    have m : b.toNat % 16 * 4 % 4 = 0 := by omega
    have hv1 : UInt8.ofNat (a.toNat / 4 * 4 + (a.toNat % 4 * 16 + b.toNat / 16) / 16) = a :=
      byte_eq (by omega)
    have hv2 : UInt8.ofNat ((a.toNat % 4 * 16 + b.toNat / 16) % 16 * 16 + b.toNat % 16 * 4 / 4)
        = b := byte_eq (by omega)
    simp only [enc, List.cons_append, List.nil_append, go, ite_ne n1, u1, u2, u3, ite_ne p3,
      m, hv1, hv2, ite_true]
  | a :: b :: c :: vs, rest => by
    have ih := go_complete vs rest
    have ha := a.toNat_lt
    have hb := b.toNat_lt
    have hc := c.toNat_lt
    have u1 := unsym_sym (a.toNat / 4) (by omega)
    have u2 := unsym_sym (a.toNat % 4 * 16 + b.toNat / 16) (by omega)
    have u3 := unsym_sym (b.toNat % 16 * 4 + c.toNat / 64) (by omega)
    have u4 := unsym_sym (c.toNat % 64) (by omega)
    have n1 := sym_ne_nl (a.toNat / 4) (by omega)
    have p3 := sym_ne_pad (b.toNat % 16 * 4 + c.toNat / 64) (by omega)
    have p4 := sym_ne_pad (c.toNat % 64) (by omega)
    have hv1 : UInt8.ofNat (a.toNat / 4 * 4 + (a.toNat % 4 * 16 + b.toNat / 16) / 16) = a :=
      byte_eq (by omega)
    have hv2 : UInt8.ofNat ((a.toNat % 4 * 16 + b.toNat / 16) % 16 * 16 +
        (b.toNat % 16 * 4 + c.toNat / 64) / 4) = b := byte_eq (by omega)
    have hv3 : UInt8.ofNat ((b.toNat % 16 * 4 + c.toNat / 64) % 4 * 64 + c.toNat % 64) = c :=
      byte_eq (by omega)
    simp only [enc, List.cons_append, go, ite_ne n1, u1, u2, u3, u4,
      ite_ne p3, ite_ne p4, hv1, hv2, hv3, ih]

theorem parse_complete {v : T} (rest : List UInt8) (hv : Valid v) :
    parse (encode v ++ rest) = some (v, rest) := by
  have _ := hv
  have := go_complete v rest
  simp only [encode, List.append_assoc, List.singleton_append]
  exact this

end Submission.Base64Line
