import Bench.Spec.Chunked

namespace Submission.Chunked
open Bench.Chunked

/-- Lowercase hexadecimal digit test. -/
def isHex (b : UInt8) : Bool :=
  (decide (48 ≤ b) && decide (b ≤ 57)) || (decide (97 ≤ b) && decide (b ≤ 102))

def digitVal (b : UInt8) : Nat :=
  if b ≤ 57 then b.toNat - 48 else b.toNat - 87

def hexVal (l : List UInt8) : Nat :=
  l.foldl (fun acc b => acc * 16 + digitVal b) 0

def parseChunks : Nat → List UInt8 → Option (T × List UInt8)
  | 0, _ => none
  | fuel + 1, inp =>
    if inp.takeWhile isHex = hexNum (hexVal (inp.takeWhile isHex)) then
      match inp.dropWhile isHex with
      | 13 :: 10 :: r' =>
        if hexVal (inp.takeWhile isHex) = 0 then
          match r' with
          | 13 :: 10 :: r'' => some ([], r'')
          | _ => none
        else if hexVal (inp.takeWhile isHex) < 2 ^ 32 ∧
            hexVal (inp.takeWhile isHex) ≤ r'.length then
          match r'.drop (hexVal (inp.takeWhile isHex)) with
          | 13 :: 10 :: r'' =>
            match parseChunks fuel r'' with
            | some (cs, rest) => some (r'.take (hexVal (inp.takeWhile isHex)) :: cs, rest)
            | none => none
          | _ => none
        else none
      | _ => none
    else none

def parse (inp : List UInt8) : Option (T × List UInt8) :=
  parseChunks (inp.length + 1) inp

/-! ## Lemmas about hex digits -/

theorem hexDigit_isHex : ∀ d, d < 16 → isHex (hexDigit d) = true := by decide

theorem digitVal_hexDigit : ∀ d, d < 16 → digitVal (hexDigit d) = d := by decide

theorem hexVal_append (l : List UInt8) (b : UInt8) :
    hexVal (l ++ [b]) = hexVal l * 16 + digitVal b := by
  simp [hexVal, List.foldl_append]

theorem hexVal_hexNum (n : Nat) : hexVal (hexNum n) = n := by
  rw [hexNum]
  split
  · rename_i h
    simp [hexVal, digitVal_hexDigit n h]
  · rename_i h
    rw [hexVal_append, hexVal_hexNum (n / 16), digitVal_hexDigit (n % 16) (Nat.mod_lt _ (by decide))]
    omega
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

theorem hexNum_isHex (n : Nat) : ∀ b ∈ hexNum n, isHex b = true := by
  rw [hexNum]
  split
  · rename_i h
    intro b hb
    simp at hb
    subst hb
    exact hexDigit_isHex n h
  · rename_i h
    intro b hb
    simp only [List.mem_append, List.mem_singleton] at hb
    rcases hb with hb | hb
    · exact hexNum_isHex (n / 16) b hb
    · subst hb
      exact hexDigit_isHex _ (Nat.mod_lt _ (by decide))
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

theorem hexNum_zero : hexNum 0 = [48] := by
  rw [hexNum]
  rfl

theorem hexNum_ne_nil (n : Nat) : hexNum n ≠ [] := by
  rw [hexNum]
  split
  · simp
  · simp

theorem tw_hex (l r : List UInt8) (hl : ∀ b ∈ l, isHex b = true) :
    (l ++ 13 :: r).takeWhile isHex = l ∧ (l ++ 13 :: r).dropWhile isHex = 13 :: r := by
  induction l with
  | nil =>
    have : isHex 13 = false := by decide
    simp [this]
  | cons a l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hl
    have h2 := ih hl.2
    simp [hl.1, h2.1, h2.2]

/-! ## Soundness -/

theorem chunks_sound : ∀ (fuel : Nat) (inp rest : List UInt8) (v : T),
    parseChunks fuel inp = some (v, rest) →
      Valid v ∧ inp = encodeChunks v ++ ([48, 13, 10, 13, 10] ++ rest)
  | 0, inp, rest, v, h => by simp [parseChunks] at h
  | fuel + 1, inp, rest, v, h => by
    simp only [parseChunks] at h
    have hsplit := List.takeWhile_append_dropWhile (p := isHex) (l := inp)
    generalize List.takeWhile isHex inp = ds at h hsplit
    generalize hn : hexVal ds = n at h
    generalize List.dropWhile isHex inp = r at h hsplit
    subst hsplit
    split at h
    · rename_i hds
      subst hds
      split at h
      · rename_i r'
        split at h
        · rename_i hn0
          subst hn0
          split at h
          · rename_i r''
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            refine ⟨by simp [Valid], ?_⟩
            simp [encodeChunks, hexNum_zero]
          · simp at h
        · rename_i hn0
          split at h
          · rename_i hlt
            split at h
            · rename_i r'' hdrop
              split at h
              · rename_i cs rest' hrec
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                obtain ⟨hv, he⟩ := chunks_sound fuel r'' _ cs hrec
                have hlen : (r'.take n).length = n := by
                  simp [List.length_take]; omega
                refine ⟨?_, ?_⟩
                · intro c hc
                  simp only [List.mem_cons] at hc
                  rcases hc with hc | hc
                  · subst hc; rw [hlen]; omega
                  · exact hv c hc
                · have hr' : r' = r'.take n ++ 13 :: 10 :: r'' := by
                    rw [← hdrop, List.take_append_drop]
                  rw [hr', he]
                  simp [encodeChunks, hlen, crlf]
              · simp at h
            · simp at h
          · simp at h
      · simp at h
    · simp at h

/-! ## Completeness -/

theorem encodeChunks_length (v : T) : v.length ≤ (encodeChunks v).length := by
  induction v with
  | nil => simp
  | cons c cs ih =>
    simp only [encodeChunks, List.length_append, List.length_cons]
    have := hexNum_ne_nil c.length
    have : 0 < (hexNum c.length).length := List.length_pos_iff.mpr this
    omega

theorem chunks_complete (rest : List UInt8) : ∀ (v : T) (fuel : Nat), Valid v →
    v.length < fuel →
      parseChunks fuel (encodeChunks v ++ ([48, 13, 10, 13, 10] ++ rest)) = some (v, rest)
  | [], fuel, _, hf => by
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    have hin : encodeChunks [] ++ ([48, 13, 10, 13, 10] ++ rest)
        = hexNum 0 ++ 13 :: (10 :: 13 :: 10 :: rest) := by
      simp [encodeChunks, hexNum_zero]
    rw [hin]
    have h := tw_hex (hexNum 0) (10 :: 13 :: 10 :: rest) (hexNum_isHex 0)
    simp only [parseChunks, h.1, h.2, hexVal_hexNum]
    simp
  | c :: cs, fuel, hv, hf => by
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    have hc := hv c (by simp)
    have hcs : Valid cs := fun d hd => hv d (by simp [hd])
    have hin : encodeChunks (c :: cs) ++ ([48, 13, 10, 13, 10] ++ rest)
        = hexNum c.length ++ 13 :: (10 :: (c ++ 13 :: 10 ::
            (encodeChunks cs ++ ([48, 13, 10, 13, 10] ++ rest)))) := by
      simp [encodeChunks, crlf]
    rw [hin]
    have h := tw_hex (hexNum c.length) (10 :: (c ++ 13 :: 10 ::
            (encodeChunks cs ++ ([48, 13, 10, 13, 10] ++ rest)))) (hexNum_isHex _)
    have ih := chunks_complete rest cs f hcs (by simp at hf; omega)
    have hne : c.length ≠ 0 := by omega
    have hlt : c.length < 2 ^ 32 ∧ c.length ≤ (c ++ 13 :: 10 ::
        (encodeChunks cs ++ ([48, 13, 10, 13, 10] ++ rest))).length := by
      refine ⟨hc.2, ?_⟩
      simp
    simp only [parseChunks, h.1, h.2, hexVal_hexNum, hlt, hne,
      List.drop_left, List.take_left, ih]
    simp

/-! ## Main theorems -/

theorem parse_sound {inp rest : List UInt8} {v : T}
    (h : parse inp = some (v, rest)) : Valid v ∧ inp = encode v ++ rest := by
  obtain ⟨hv, he⟩ := chunks_sound _ _ _ _ h
  refine ⟨hv, ?_⟩
  rw [he]
  simp [encode, crlf]

theorem parse_complete {v : T} (rest : List UInt8) (hv : Valid v) :
    parse (encode v ++ rest) = some (v, rest) := by
  have he : encode v ++ rest = encodeChunks v ++ ([48, 13, 10, 13, 10] ++ rest) := by
    simp [encode, crlf]
  rw [he]
  apply chunks_complete rest v _ hv
  have := encodeChunks_length v
  simp only [List.length_append]
  omega

end Submission.Chunked
