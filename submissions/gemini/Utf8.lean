import Bench.Spec.Utf8

namespace Submission.Utf8
open Bench.Utf8

def parse : List UInt8 → Option (T × List UInt8)
  | b0 :: rest =>
    let n0 := b0.toNat
    if n0 < 0x80 then
      some (n0, rest)
    else if 0xC0 ≤ n0 ∧ n0 < 0xE0 then
      match rest with
      | b1 :: rest' =>
        let n1 := b1.toNat
        if 0x80 ≤ n1 ∧ n1 < 0xC0 then
          let c := (n0 - 0xC0) * 64 + (n1 - 0x80)
          if 0x80 ≤ c then some (c, rest') else none
        else none
      | _ => none
    else if 0xE0 ≤ n0 ∧ n0 < 0xF0 then
      match rest with
      | b1 :: b2 :: rest' =>
        let n1 := b1.toNat
        let n2 := b2.toNat
        if 0x80 ≤ n1 ∧ n1 < 0xC0 ∧ 0x80 ≤ n2 ∧ n2 < 0xC0 then
          let c := (n0 - 0xE0) * 4096 + (n1 - 0x80) * 64 + (n2 - 0x80)
          if 0x800 ≤ c ∧ (c < 0xD800 ∨ 0xDFFF < c) then some (c, rest') else none
        else none
      | _ => none
    else if 0xF0 ≤ n0 ∧ n0 < 0xF8 then
      match rest with
      | b1 :: b2 :: b3 :: rest' =>
        let n1 := b1.toNat
        let n2 := b2.toNat
        let n3 := b3.toNat
        if 0x80 ≤ n1 ∧ n1 < 0xC0 ∧ 0x80 ≤ n2 ∧ n2 < 0xC0 ∧ 0x80 ≤ n3 ∧ n3 < 0xC0 then
          let c := (n0 - 0xF0) * 262144 + (n1 - 0x80) * 4096 + (n2 - 0x80) * 64 + (n3 - 0x80)
          if 0x10000 ≤ c ∧ c < 0x110000 then some (c, rest') else none
        else none
      | _ => none
    else none
  | [] => none

private theorem uint8_eq_ofNat {b : UInt8} {n : Nat} (h : b.toNat = n) : b = UInt8.ofNat n := by
  subst h
  exact UInt8.ofNat_toNat.symm

private theorem toNat_ofNat_lt {n : Nat} (h : n < 256) : (UInt8.ofNat n).toNat = n :=
  UInt8.toNat_ofNat_of_lt h

theorem parse_sound {inp rest : List UInt8} {v : T}
    (h : parse inp = some (v, rest)) : Valid v ∧ inp = encode v ++ rest := by
  cases inp with
  | nil => simp [parse] at h
  | cons b0 r0 =>
    dsimp only [parse] at h
    split at h
    · injection h with h; injection h with hv hr
      subst hv; subst hr
      refine ⟨?_, ?_⟩
      · unfold Valid; dsimp only [T]; exact ⟨by omega, Or.inl (by omega)⟩
      · unfold encode; dsimp only [T]
        split
        · simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true]
          exact uint8_eq_ofNat rfl
        · omega
    · split at h
      · cases r0 with
        | nil => simp at h
        | cons b1 r1 =>
          dsimp only at h
          split at h
          · split at h
            · injection h with h; injection h with hv hr
              subst hv; subst hr
              refine ⟨?_, ?_⟩
              · unfold Valid; dsimp only [T]; exact ⟨by omega, Or.inl (by omega)⟩
              · unfold encode; dsimp only [T]
                split
                · omega
                · split
                  · simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true]
                    exact ⟨uint8_eq_ofNat (by omega), uint8_eq_ofNat (by omega)⟩
                  · omega
            · simp at h
          · simp at h
      · split at h
        · cases r0 with
          | nil => simp at h
          | cons b1 r1 =>
            cases r1 with
            | nil => simp at h
            | cons b2 r2 =>
              dsimp only at h
              split at h
              · split at h
                · rename_i h_range
                  injection h with h; injection h with hv hr
                  subst hv; subst hr
                  refine ⟨?_, ?_⟩
                  · unfold Valid; dsimp only [T]; exact ⟨by omega, h_range.2⟩
                  · unfold encode; dsimp only [T]
                    split
                    · omega
                    · split
                      · omega
                      · split
                        · simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true]
                          exact ⟨uint8_eq_ofNat (by omega), uint8_eq_ofNat (by omega),
                            uint8_eq_ofNat (by omega)⟩
                        · omega
                · simp at h
              · simp at h
        · split at h
          · cases r0 with
            | nil => simp at h
            | cons b1 r1 =>
              cases r1 with
              | nil => simp at h
              | cons b2 r2 =>
                cases r2 with
                | nil => simp at h
                | cons b3 r3 =>
                  dsimp only at h
                  split at h
                  · split at h
                    · injection h with h; injection h with hv hr
                      subst hv; subst hr
                      refine ⟨?_, ?_⟩
                      · unfold Valid; dsimp only [T]; exact ⟨by omega, Or.inr (by omega)⟩
                      · unfold encode; dsimp only [T]
                        split
                        · omega
                        · split
                          · omega
                          · split
                            · omega
                            · simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true]
                              exact ⟨uint8_eq_ofNat (by omega), uint8_eq_ofNat (by omega),
                                uint8_eq_ofNat (by omega), uint8_eq_ofNat (by omega)⟩
                    · simp at h
                  · simp at h
          · simp at h

theorem parse_complete {v : T} (rest : List UInt8) (hv : Valid v) :
    parse (encode v ++ rest) = some (v, rest) := by
  change Nat at v
  unfold Valid at hv
  unfold encode
  dsimp only [T] at hv ⊢
  rcases hv with ⟨hlt, hsur⟩
  split
  · simp only [List.cons_append, List.nil_append, parse]
    rw [toNat_ofNat_lt (by omega)]
    split
    · rfl
    · omega
  · split
    · simp only [List.cons_append, List.nil_append, parse]
      rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
      split
      · omega
      · split
        · split
          · split
            · simp only [Option.some.injEq, Prod.mk.injEq, and_true]; dsimp only [T]; omega
            · omega
          · omega
        · omega
    · split
      · simp only [List.cons_append, List.nil_append, parse]
        rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
        split
        · omega
        · split
          · omega
          · split
            · split
              · split
                · simp only [Option.some.injEq, Prod.mk.injEq, and_true]; dsimp only [T]; omega
                · exfalso; rcases hsur with h | h <;> omega
              · omega
            · omega
      · simp only [List.cons_append, List.nil_append, parse]
        rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega),
          toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
        split
        · omega
        · split
          · omega
          · split
            · omega
            · split
              · split
                · split
                  · simp only [Option.some.injEq, Prod.mk.injEq, and_true]; dsimp only [T]; omega
                  · omega
                · omega
              · omega

end Submission.Utf8
