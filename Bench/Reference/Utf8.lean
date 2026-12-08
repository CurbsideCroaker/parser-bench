import Bench.Spec.Utf8

namespace Submission.Utf8
open Bench.Utf8

/-- A continuation byte `10xxxxxx`. -/
def cont (b : UInt8) : Bool := 128 ≤ b.toNat && b.toNat < 192

def parse : List UInt8 → Option (T × List UInt8)
  | a :: rest =>
    if a.toNat < 0x80 then some (a.toNat, rest)
    else if 0xC0 ≤ a.toNat ∧ a.toNat < 0xE0 then
      match rest with
      | b :: r =>
        if cont b then
          if 0x80 ≤ (a.toNat - 0xC0) * 64 + (b.toNat - 0x80) then
            some ((a.toNat - 0xC0) * 64 + (b.toNat - 0x80), r)
          else none
        else none
      | _ => none
    else if 0xE0 ≤ a.toNat ∧ a.toNat < 0xF0 then
      match rest with
      | b :: c :: r =>
        if cont b && cont c then
          if 0x800 ≤ (a.toNat - 0xE0) * 4096 + (b.toNat - 0x80) * 64 + (c.toNat - 0x80) ∧
              ((a.toNat - 0xE0) * 4096 + (b.toNat - 0x80) * 64 + (c.toNat - 0x80) < 0xD800 ∨
                0xDFFF < (a.toNat - 0xE0) * 4096 + (b.toNat - 0x80) * 64 + (c.toNat - 0x80)) then
            some ((a.toNat - 0xE0) * 4096 + (b.toNat - 0x80) * 64 + (c.toNat - 0x80), r)
          else none
        else none
      | _ => none
    else if 0xF0 ≤ a.toNat ∧ a.toNat < 0xF8 then
      match rest with
      | b :: c :: d :: r =>
        if cont b && cont c && cont d then
          if 0x10000 ≤ (a.toNat - 0xF0) * 262144 + (b.toNat - 0x80) * 4096 +
                (c.toNat - 0x80) * 64 + (d.toNat - 0x80) ∧
              (a.toNat - 0xF0) * 262144 + (b.toNat - 0x80) * 4096 +
                (c.toNat - 0x80) * 64 + (d.toNat - 0x80) < 0x110000 then
            some ((a.toNat - 0xF0) * 262144 + (b.toNat - 0x80) * 4096 +
              (c.toNat - 0x80) * 64 + (d.toNat - 0x80), r)
          else none
        else none
      | _ => none
    else none
  | [] => none

theorem byte_of_toNat {b : UInt8} {n : Nat} (h : b.toNat = n) (hn : n < 256) : b = UInt8.ofNat n := by
  apply UInt8.toNat_inj.mp
  simp [UInt8.toNat_ofNat', h]
  omega

theorem toNat_ofNat {n : Nat} (h : n < 256) : (UInt8.ofNat n).toNat = n := by
  simp [UInt8.toNat_ofNat']; omega

theorem valid_of {v : Nat} (h1 : v < 0x110000) (h2 : v < 0xD800 ∨ 0xDFFF < v) : Valid v :=
  ⟨h1, h2⟩

theorem parse_sound {inp rest : List UInt8} {v : Nat}
    (h : parse inp = some (v, rest)) : Valid v ∧ inp = encode v ++ rest := by
  match inp with
  | [] => simp [parse] at h
  | a :: tl =>
    have ha := a.toNat_lt
    simp only [parse] at h
    by_cases h1 : a.toNat < 0x80
    · simp only [h1, ite_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨valid_of (by omega) (by omega), ?_⟩
      simp [encode, h1, ← byte_of_toNat rfl ha]
    · simp only [h1, ite_false] at h
      by_cases h2 : 0xC0 ≤ a.toNat ∧ a.toNat < 0xE0
      · simp only [h2, and_self, ite_true] at h
        match tl, h with
        | b :: r, h =>
          have hb := b.toNat_lt
          simp only [cont, Bool.and_eq_true, decide_eq_true_eq] at h
          split at h
          · rename_i hc
            split at h
            · rename_i hv
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              refine ⟨valid_of (by omega) (by omega), ?_⟩
              simp only [encode, show ¬ (a.toNat - 0xC0) * 64 + (b.toNat - 0x80) < 0x80 by omega,
                show (a.toNat - 0xC0) * 64 + (b.toNat - 0x80) < 0x800 by omega, ite_true, ite_false,
                List.cons_append, List.nil_append, List.cons.injEq, and_true]
              exact ⟨byte_of_toNat (by omega) (by omega), byte_of_toNat (by omega) (by omega)⟩
            · cases h
          · cases h
        | [], h => cases h
      · simp only [h2, ite_false] at h
        by_cases h3 : 0xE0 ≤ a.toNat ∧ a.toNat < 0xF0
        · simp only [h3, and_self, ite_true] at h
          match tl, h with
          | b :: c :: r, h =>
            have hb := b.toNat_lt
            have hc' := c.toNat_lt
            simp only [cont, Bool.and_eq_true, decide_eq_true_eq] at h
            split at h
            · rename_i hc
              split at h
              · rename_i hv
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                refine ⟨valid_of (by omega) (by omega), ?_⟩
                simp only [encode,
                  show ¬ (a.toNat - 0xE0) * 4096 + (b.toNat - 0x80) * 64 + (c.toNat - 0x80) < 0x80
                    by omega,
                  show ¬ (a.toNat - 0xE0) * 4096 + (b.toNat - 0x80) * 64 + (c.toNat - 0x80) < 0x800
                    by omega,
                  show (a.toNat - 0xE0) * 4096 + (b.toNat - 0x80) * 64 + (c.toNat - 0x80) < 0x10000
                    by omega,
                  ite_true, ite_false, List.cons_append, List.nil_append, List.cons.injEq,
                  and_true]
                exact ⟨byte_of_toNat (by omega) (by omega), byte_of_toNat (by omega) (by omega),
                  byte_of_toNat (by omega) (by omega)⟩
              · cases h
            · cases h
          | [], h => cases h
          | [_], h => cases h
        · simp only [h3, ite_false] at h
          by_cases h4 : 0xF0 ≤ a.toNat ∧ a.toNat < 0xF8
          · simp only [h4, and_self, ite_true] at h
            match tl, h with
            | b :: c :: d :: r, h =>
              have hb := b.toNat_lt
              have hc' := c.toNat_lt
              have hd := d.toNat_lt
              simp only [cont, Bool.and_eq_true, decide_eq_true_eq] at h
              split at h
              · rename_i hc
                split at h
                · rename_i hv
                  simp only [Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  refine ⟨valid_of (by omega) (by omega), ?_⟩
                  simp only [encode,
                    show ¬ (a.toNat - 0xF0) * 262144 + (b.toNat - 0x80) * 4096 +
                      (c.toNat - 0x80) * 64 + (d.toNat - 0x80) < 0x80 by omega,
                    show ¬ (a.toNat - 0xF0) * 262144 + (b.toNat - 0x80) * 4096 +
                      (c.toNat - 0x80) * 64 + (d.toNat - 0x80) < 0x800 by omega,
                    show ¬ (a.toNat - 0xF0) * 262144 + (b.toNat - 0x80) * 4096 +
                      (c.toNat - 0x80) * 64 + (d.toNat - 0x80) < 0x10000 by omega,
                    ite_false, List.cons_append, List.nil_append, List.cons.injEq,
                    and_true]
                  exact ⟨byte_of_toNat (by omega) (by omega), byte_of_toNat (by omega) (by omega),
                    byte_of_toNat (by omega) (by omega), byte_of_toNat (by omega) (by omega)⟩
                · cases h
              · cases h
            | [], h => cases h
            | [_], h => cases h
            | [_, _], h => cases h
          · simp [h4] at h

theorem parse_complete {v : Nat} (rest : List UInt8) (hv : Valid v) :
    parse (encode v ++ rest) = some (v, rest) := by
  have hv1 : v < 0x110000 := hv.1
  have hv2 : v < 0xD800 ∨ 0xDFFF < v := hv.2
  unfold encode
  by_cases h1 : v < 0x80
  · simp only [h1, ite_true, List.cons_append, List.nil_append, parse, toNat_ofNat (by omega : v < 256)]
  · by_cases h2 : v < 0x800
    · simp only [h1, h2, ite_true, ite_false, List.cons_append, List.nil_append, parse, cont,
        toNat_ofNat (by omega : 0xC0 + v / 64 < 256), toNat_ofNat (by omega : 0x80 + v % 64 < 256)]
      simp only [show ¬ 0xC0 + v / 64 < 0x80 by omega, ite_false,
        show 0xC0 ≤ 0xC0 + v / 64 ∧ 0xC0 + v / 64 < 0xE0 by omega, ite_true]
      simp only [show (128 ≤ 0x80 + v % 64 && 0x80 + v % 64 < 192) = true by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; omega, ite_true]
      simp only [and_self, ite_true]
      rw [show (0xC0 + v / 64 - 0xC0) * 64 + (0x80 + v % 64 - 0x80) = v by omega]
      simp only [show 0x80 ≤ v by omega, ite_true]
    · by_cases h3 : v < 0x10000
      · simp only [h1, h2, h3, ite_true, ite_false, List.cons_append, List.nil_append, parse, cont,
          toNat_ofNat (by omega : 0xE0 + v / 4096 < 256),
          toNat_ofNat (by omega : 0x80 + v / 64 % 64 < 256),
          toNat_ofNat (by omega : 0x80 + v % 64 < 256)]
        simp only [show ¬ 0xE0 + v / 4096 < 0x80 by omega, ite_false,
          show ¬ (0xC0 ≤ 0xE0 + v / 4096 ∧ 0xE0 + v / 4096 < 0xE0) by omega,
          show 0xE0 ≤ 0xE0 + v / 4096 ∧ 0xE0 + v / 4096 < 0xF0 by omega, ite_true]
        simp only [show (128 ≤ 0x80 + v / 64 % 64 && 0x80 + v / 64 % 64 < 192) = true by
            simp only [Bool.and_eq_true, decide_eq_true_eq]; omega,
          show (128 ≤ 0x80 + v % 64 && 0x80 + v % 64 < 192) = true by
            simp only [Bool.and_eq_true, decide_eq_true_eq]; omega, Bool.and_self, ite_true]
        simp only [and_self, ite_true]
        rw [show (0xE0 + v / 4096 - 0xE0) * 4096 + (0x80 + v / 64 % 64 - 0x80) * 64 +
          (0x80 + v % 64 - 0x80) = v by omega]
        simp only [show 0x800 ≤ v by omega, show (v < 0xD800 ∨ 0xDFFF < v) by omega, and_self, ite_true]
      · simp only [h1, h2, h3, ite_false, List.cons_append, List.nil_append, parse, cont,
          toNat_ofNat (by omega : 0xF0 + v / 262144 < 256),
          toNat_ofNat (by omega : 0x80 + v / 4096 % 64 < 256),
          toNat_ofNat (by omega : 0x80 + v / 64 % 64 < 256),
          toNat_ofNat (by omega : 0x80 + v % 64 < 256)]
        simp only [show ¬ 0xF0 + v / 262144 < 0x80 by omega, ite_false,
          show ¬ (0xC0 ≤ 0xF0 + v / 262144 ∧ 0xF0 + v / 262144 < 0xE0) by omega,
          show ¬ (0xE0 ≤ 0xF0 + v / 262144 ∧ 0xF0 + v / 262144 < 0xF0) by omega,
          show 0xF0 ≤ 0xF0 + v / 262144 ∧ 0xF0 + v / 262144 < 0xF8 by omega, ite_true]
        simp only [show (128 ≤ 0x80 + v / 4096 % 64 && 0x80 + v / 4096 % 64 < 192) = true by
            simp only [Bool.and_eq_true, decide_eq_true_eq]; omega,
          show (128 ≤ 0x80 + v / 64 % 64 && 0x80 + v / 64 % 64 < 192) = true by
            simp only [Bool.and_eq_true, decide_eq_true_eq]; omega,
          show (128 ≤ 0x80 + v % 64 && 0x80 + v % 64 < 192) = true by
            simp only [Bool.and_eq_true, decide_eq_true_eq]; omega, Bool.and_self, ite_true]
        simp only [and_self, ite_true]
        rw [show (0xF0 + v / 262144 - 0xF0) * 262144 + (0x80 + v / 4096 % 64 - 0x80) * 4096 +
          (0x80 + v / 64 % 64 - 0x80) * 64 + (0x80 + v % 64 - 0x80) = v by omega]
        simp only [show 0x10000 ≤ v by omega, show v < 0x110000 by omega, and_self, ite_true]

end Submission.Utf8
