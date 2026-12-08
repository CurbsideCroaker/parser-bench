import Bench.Spec.DerTlv

namespace Submission.DerTlv
open Bench.DerTlv

private def takeExactAux : Nat → List UInt8 → List UInt8 → Option (List UInt8 × List UInt8)
  | 0, acc, xs => some (acc.reverse, xs)
  | _ + 1, _, [] => none
  | n + 1, acc, x :: xs => takeExactAux n (x :: acc) xs

private def takeExact (n : Nat) (xs : List UInt8) : Option (List UInt8 × List UInt8) :=
  takeExactAux n [] xs

private def parseLen : List UInt8 → Option (Nat × List UInt8)
  | b0 :: rest =>
    if b0.toNat < 128 then
      some (b0.toNat, rest)
    else if b0 = 0x81 then
      match rest with
      | b1 :: rest' =>
        if 128 ≤ b1.toNat then some (b1.toNat, rest') else none
      | _ => none
    else if b0 = 0x82 then
      match rest with
      | b1 :: b2 :: rest' =>
        if 0 < b1.toNat then
          some (b1.toNat * 256 + b2.toNat, rest')
        else none
      | _ => none
    else if b0 = 0x83 then
      match rest with
      | b1 :: b2 :: b3 :: rest' =>
        if 0 < b1.toNat then
          some ((b1.toNat * 256 + b2.toNat) * 256 + b3.toNat, rest')
        else none
      | _ => none
    else if b0 = 0x84 then
      match rest with
      | b1 :: b2 :: b3 :: b4 :: rest' =>
        if 0 < b1.toNat then
          some (((b1.toNat * 256 + b2.toNat) * 256 + b3.toNat) * 256 + b4.toNat, rest')
        else none
      | _ => none
    else
      none
  | [] => none

def parse : List UInt8 → Option (T × List UInt8)
  | tag :: rest =>
    if tag.toNat % 32 ≠ 31 then
      match parseLen rest with
      | some (len, rest1) =>
        match takeExact len rest1 with
        | some (contents, rest2) => some ({ tag := tag, contents := contents }, rest2)
        | none => none
      | none => none
    else
      none
  | [] => none

private theorem takeExactAux_sound :
    ∀ (n : Nat) (acc xs ys rest : List UInt8),
      takeExactAux n acc xs = some (ys, rest) →
      ys.length = acc.length + n ∧ acc.reverse ++ xs = ys ++ rest
  | 0, acc, xs, ys, rest, h => by
    simp only [takeExactAux, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp
  | _ + 1, _, [], _, _, h => by
    simp [takeExactAux] at h
  | n + 1, acc, x :: xs, ys, rest, h => by
    simp only [takeExactAux] at h
    have ⟨hlen, happ⟩ := takeExactAux_sound n (x :: acc) xs ys rest h
    constructor
    · simp only [List.length_cons] at hlen
      omega
    · simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at happ
      exact happ

private theorem takeExact_sound {n : Nat} {xs ys rest : List UInt8}
    (h : takeExact n xs = some (ys, rest)) :
    ys.length = n ∧ xs = ys ++ rest := by
  have ⟨hlen, happ⟩ := takeExactAux_sound n [] xs ys rest h
  simp at hlen happ
  exact ⟨hlen, happ⟩

private theorem takeExactAux_complete :
    ∀ (ys acc rest : List UInt8),
      takeExactAux ys.length acc (ys ++ rest) = some (acc.reverse ++ ys, rest)
  | [], acc, rest => by
    simp [takeExactAux]
  | y :: ys, acc, rest => by
    simp only [List.length_cons, List.cons_append, takeExactAux]
    rw [takeExactAux_complete ys (y :: acc) rest]
    simp

private theorem takeExact_complete (ys rest : List UInt8) :
    takeExact ys.length (ys ++ rest) = some (ys, rest) := by
  simpa [takeExact] using takeExactAux_complete ys [] rest

private theorem uint8_ofNat_eq_of_toNat {b : UInt8} {n : Nat} (h : n = b.toNat) :
    UInt8.ofNat n = b := by
  subst h
  exact UInt8.ofNat_toNat

private theorem parseLen_sound {inp rest : List UInt8} {n : Nat}
    (h : parseLen inp = some (n, rest)) :
    n < 2 ^ 32 ∧ inp = encodeLen n ++ rest := by
  cases inp with
  | nil => simp [parseLen] at h
  | cons b0 tail =>
    simp only [parseLen] at h
    split at h
    · rename_i hlt
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨by omega, ?_⟩
      simp [encodeLen, hlt, UInt8.ofNat_toNat]
    · split at h
      · rename_i hge hb0
        subst hb0
        cases tail with
        | nil => simp at h
        | cons b1 tail1 =>
          simp only at h
          split at h
          · rename_i hb1
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            have h1 := b1.toNat_lt
            refine ⟨by omega, ?_⟩
            have hnot128 : ¬ b1.toNat < 128 := by omega
            have hlt256 : b1.toNat < 2 ^ 8 := by omega
            simp only [encodeLen, hnot128, ↓reduceIte, hlt256, Bench.be, List.nil_append,
              List.cons_append]
            congr 1; congr 1
            exact (uint8_ofNat_eq_of_toNat (by omega)).symm
          · simp at h
      · split at h
        · rename_i hge hne81 hb0
          subst hb0
          cases tail with
          | nil => simp at h
          | cons b1 tail1 =>
            cases tail1 with
            | nil => simp at h
            | cons b2 tail2 =>
              simp only at h
              split at h
              · rename_i hb1
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                have h1 := b1.toNat_lt
                have h2 := b2.toNat_lt
                refine ⟨by omega, ?_⟩
                have hn1 : ¬ b1.toNat * 256 + b2.toNat < 128 := by omega
                have hn2 : ¬ b1.toNat * 256 + b2.toNat < 2 ^ 8 := by omega
                have hn3 : b1.toNat * 256 + b2.toNat < 2 ^ 16 := by omega
                simp only [encodeLen, hn1, hn2, hn3, ↓reduceIte, Bench.be, List.nil_append,
                  List.cons_append]
                congr 1; congr 1
                · exact (uint8_ofNat_eq_of_toNat (by omega)).symm
                · congr 1
                  exact (uint8_ofNat_eq_of_toNat (by omega)).symm
              · simp at h
        · split at h
          · rename_i hge hne81 hne82 hb0
            subst hb0
            cases tail with
            | nil => simp at h
            | cons b1 tail1 =>
              cases tail1 with
              | nil => simp at h
              | cons b2 tail2 =>
                cases tail2 with
                | nil => simp at h
                | cons b3 tail3 =>
                  simp only at h
                  split at h
                  · rename_i hb1
                    simp only [Option.some.injEq, Prod.mk.injEq] at h
                    rcases h with ⟨rfl, rfl⟩
                    have h1 := b1.toNat_lt
                    have h2 := b2.toNat_lt
                    have h3 := b3.toNat_lt
                    refine ⟨by omega, ?_⟩
                    have hn1 : ¬ (b1.toNat * 256 + b2.toNat) * 256 + b3.toNat < 128 := by omega
                    have hn2 : ¬ (b1.toNat * 256 + b2.toNat) * 256 + b3.toNat < 2 ^ 8 := by omega
                    have hn3 : ¬ (b1.toNat * 256 + b2.toNat) * 256 + b3.toNat < 2 ^ 16 := by omega
                    have hn4 : (b1.toNat * 256 + b2.toNat) * 256 + b3.toNat < 2 ^ 24 := by omega
                    simp only [encodeLen, hn1, hn2, hn3, hn4, ↓reduceIte, Bench.be,
                      List.nil_append, List.cons_append]
                    congr 1; congr 1
                    · exact (uint8_ofNat_eq_of_toNat (by omega)).symm
                    · congr 1
                      · exact (uint8_ofNat_eq_of_toNat (by omega)).symm
                      · congr 1
                        exact (uint8_ofNat_eq_of_toNat (by omega)).symm
                  · simp at h
          · split at h
            · rename_i hge hne81 hne82 hne83 hb0
              subst hb0
              cases tail with
              | nil => simp at h
              | cons b1 tail1 =>
                cases tail1 with
                | nil => simp at h
                | cons b2 tail2 =>
                  cases tail2 with
                  | nil => simp at h
                  | cons b3 tail3 =>
                    cases tail3 with
                    | nil => simp at h
                    | cons b4 tail4 =>
                      simp only at h
                      split at h
                      · rename_i hb1
                        simp only [Option.some.injEq, Prod.mk.injEq] at h
                        rcases h with ⟨rfl, rfl⟩
                        have h1 := b1.toNat_lt
                        have h2 := b2.toNat_lt
                        have h3 := b3.toNat_lt
                        have h4 := b4.toNat_lt
                        refine ⟨by omega, ?_⟩
                        have hn1 : ¬ ((b1.toNat * 256 + b2.toNat) * 256 + b3.toNat) * 256 + b4.toNat < 128 := by omega
                        have hn2 : ¬ ((b1.toNat * 256 + b2.toNat) * 256 + b3.toNat) * 256 + b4.toNat < 2 ^ 8 := by omega
                        have hn3 : ¬ ((b1.toNat * 256 + b2.toNat) * 256 + b3.toNat) * 256 + b4.toNat < 2 ^ 16 := by omega
                        have hn4 : ¬ ((b1.toNat * 256 + b2.toNat) * 256 + b3.toNat) * 256 + b4.toNat < 2 ^ 24 := by omega
                        simp only [encodeLen, hn1, hn2, hn3, hn4, ↓reduceIte, Bench.be,
                          List.nil_append, List.cons_append]
                        congr 1; congr 1
                        · exact (uint8_ofNat_eq_of_toNat (by omega)).symm
                        · congr 1
                          · exact (uint8_ofNat_eq_of_toNat (by omega)).symm
                          · congr 1
                            · exact (uint8_ofNat_eq_of_toNat (by omega)).symm
                            · congr 1
                              exact (uint8_ofNat_eq_of_toNat (by omega)).symm
                      · simp at h
            · simp at h

private theorem parseLen_complete {n : Nat} (rest : List UInt8) (hn : n < 2 ^ 32) :
    parseLen (encodeLen n ++ rest) = some (n, rest) := by
  unfold encodeLen
  by_cases h0 : n < 128
  · simp only [h0, ↓reduceIte, List.cons_append, List.nil_append, parseLen]
    have hmod : n % 256 = n := by omega
    simp [hmod, h0]
  · by_cases h1 : n < 2 ^ 8
    · simp only [h0, h1, ↓reduceIte, Bench.be, List.nil_append, List.cons_append, parseLen,
        UInt8.toNat_ofNat]
      have hmod : n % 256 % 256 = n := by omega
      have hge : 128 ≤ n := by omega
      simp [hmod, hge]
    · by_cases h2 : n < 2 ^ 16
      · simp only [h0, h1, h2, ↓reduceIte, Bench.be, List.nil_append, List.cons_append, parseLen,
          UInt8.toNat_ofNat]
        have h82_ne1 : (0x82 : UInt8) ≠ 0x81 := by decide
        simp only [h82_ne1, ↓reduceIte]
        simp
        omega
      · by_cases h3 : n < 2 ^ 24
        · simp only [h0, h1, h2, h3, ↓reduceIte, Bench.be, List.nil_append, List.cons_append,
            parseLen, UInt8.toNat_ofNat]
          have h83_ne1 : (0x83 : UInt8) ≠ 0x81 := by decide
          have h83_ne2 : (0x83 : UInt8) ≠ 0x82 := by decide
          simp only [h83_ne1, h83_ne2, ↓reduceIte]
          simp
          omega
        · simp only [h0, h1, h2, h3, ↓reduceIte, Bench.be, List.nil_append, List.cons_append,
            parseLen, UInt8.toNat_ofNat]
          have h84_ne1 : (0x84 : UInt8) ≠ 0x81 := by decide
          have h84_ne2 : (0x84 : UInt8) ≠ 0x82 := by decide
          have h84_ne3 : (0x84 : UInt8) ≠ 0x83 := by decide
          simp only [h84_ne1, h84_ne2, h84_ne3, ↓reduceIte]
          simp
          omega

theorem parse_sound {inp rest : List UInt8} {v : T}
    (h : parse inp = some (v, rest)) : Valid v ∧ inp = encode v ++ rest := by
  cases inp with
  | nil => simp [parse] at h
  | cons tag tail =>
    simp only [parse] at h
    split at h
    · rename_i htag
      cases hlen : parseLen tail with
      | none => simp [hlen] at h
      | some p =>
        rcases p with ⟨len, rest1⟩
        simp only [hlen] at h
        cases htake : takeExact len rest1 with
        | none => simp [htake] at h
        | some q =>
          rcases q with ⟨contents, rest2⟩
          simp only [htake, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have ⟨hbound, htail⟩ := parseLen_sound hlen
          have ⟨hcnt_len, hrest1⟩ := takeExact_sound htake
          constructor
          · exact ⟨htag, by simp [hcnt_len, hbound]⟩
          · simp only [encode, List.cons_append, List.append_assoc]
            rw [htail, hcnt_len, hrest1]
    · simp at h

theorem parse_complete {v : T} (rest : List UInt8) (hv : Valid v) :
    parse (encode v ++ rest) = some (v, rest) := by
  rcases v with ⟨tag, contents⟩
  rcases hv with ⟨htag, hlen⟩
  simp only at htag hlen
  simp [encode, parse, htag, parseLen_complete (contents ++ rest) hlen, takeExact_complete]

end Submission.DerTlv
