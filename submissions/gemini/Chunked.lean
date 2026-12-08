import Bench.Spec.Chunked

namespace Submission.Chunked
open Bench.Chunked

private def maxChunkSize : Nat := 2 ^ 32

private def parseHexDigit (b : UInt8) : Option Nat :=
  if 48 ≤ b.toNat && b.toNat ≤ 57 then
    some (b.toNat - 48)
  else if 97 ≤ b.toNat && b.toNat ≤ 102 then
    some (b.toNat - 87)
  else
    none

private theorem toNat_uint8_ofNat_lt {n : Nat} (h : n < 256) :
    (UInt8.ofNat n).toNat = n := by
  exact UInt8.toNat_ofNat_of_lt h

private theorem parseHexDigit_hexDigit {d : Nat} (hd : d < 16) :
    parseHexDigit (hexDigit d) = some d := by
  unfold parseHexDigit hexDigit
  split
  · rw [toNat_uint8_ofNat_lt (by omega)]
    have hcond : (48 ≤ 48 + d && 48 + d ≤ 57) = true := by
      simp
      omega
    simp only [hcond, ↓reduceIte]
    congr 1
    omega
  · rw [toNat_uint8_ofNat_lt (by omega)]
    have hcond1 : (48 ≤ 87 + d && 87 + d ≤ 57) = false := by
      simp
      omega
    have hcond2 : (97 ≤ 87 + d && 87 + d ≤ 102) = true := by
      simp
      omega
    simp only [hcond1, Bool.false_eq_true, ↓reduceIte, hcond2]
    congr 1
    omega

private theorem parseHexDigit_sound {b : UInt8} {d : Nat}
    (h : parseHexDigit b = some d) : d < 16 ∧ b = hexDigit d := by
  unfold parseHexDigit at h
  split at h
  · rename_i h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    injection h with hd
    subst hd
    refine ⟨by omega, ?_⟩
    unfold hexDigit
    simp only [show b.toNat - 48 < 10 by omega, ↓reduceIte]
    have hnat : 48 + (b.toNat - 48) = b.toNat := by omega
    rw [hnat, UInt8.ofNat_toNat]
  · split at h
    · rename_i h1 h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      injection h with hd
      subst hd
      refine ⟨by omega, ?_⟩
      unfold hexDigit
      simp only [show ¬(b.toNat - 87 < 10) by omega, ↓reduceIte]
      have hnat : 87 + (b.toNat - 87) = b.toNat := by omega
      rw [hnat, UInt8.ofNat_toNat]
    · simp at h

private theorem parseHexDigit_13 : parseHexDigit 13 = none := by
  decide

private theorem hexNum_step {acc d : Nat} (hacc : 0 < acc) (hd : d < 16) :
    hexNum (acc * 16 + d) = hexNum acc ++ [hexDigit d] := by
  rw [hexNum]
  simp only [show ¬(acc * 16 + d < 16) by omega, ↓reduceDIte]
  have hdiv : (acc * 16 + d) / 16 = acc := by omega
  have hmod : (acc * 16 + d) % 16 = d := by omega
  rw [hdiv, hmod]

private theorem hexNum_head_ne_48 (n : Nat) (hn : 0 < n) :
    ∃ b bs, hexNum n = b :: bs ∧ b ≠ 48 := by
  rw [hexNum]
  split
  · rename_i hlt
    refine ⟨hexDigit n, [], rfl, ?_⟩
    intro heq
    have hto := congrArg UInt8.toNat heq
    unfold hexDigit at hto
    have h48 : (48 : UInt8).toNat = 48 := rfl
    split at hto
    · rw [toNat_uint8_ofNat_lt (by omega), h48] at hto
      omega
    · rw [toNat_uint8_ofNat_lt (by omega), h48] at hto
      omega
  · rename_i hge
    have hdiv_pos : 0 < n / 16 := by omega
    obtain ⟨b, bs, hEq, hne⟩ := hexNum_head_ne_48 (n / 16) hdiv_pos
    refine ⟨b, bs ++ [hexDigit (n % 16)], ?_, hne⟩
    rw [hEq]
    rfl
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

private def parseHexCont (acc : Nat) : List UInt8 → Option (Nat × List UInt8)
  | [] => some (acc, [])
  | b :: bs =>
    match parseHexDigit b with
    | none => some (acc, b :: bs)
    | some d =>
      let acc' := acc * 16 + d
      if acc' < maxChunkSize then parseHexCont acc' bs else none

private theorem parseHexCont_sound {acc n : Nat} {inp rest : List UInt8}
    (hacc_pos : 0 < acc) (hacc_lt : acc < maxChunkSize)
    (h : parseHexCont acc inp = some (n, rest)) :
    0 < n ∧ n < maxChunkSize ∧ hexNum acc ++ inp = hexNum n ++ rest := by
  induction inp generalizing acc with
  | nil =>
    simp [parseHexCont] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨hacc_pos, hacc_lt, rfl⟩
  | cons b bs ih =>
    simp only [parseHexCont] at h
    cases hdig : parseHexDigit b with
    | none =>
      rw [hdig] at h
      simp at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨hacc_pos, hacc_lt, rfl⟩
    | some d =>
      rw [hdig] at h
      dsimp only at h
      split at h
      · rename_i hlt
        obtain ⟨hd_lt, rfl⟩ := parseHexDigit_sound hdig
        have hpos' : 0 < acc * 16 + d := by omega
        obtain ⟨hn_pos, hn_lt, heq⟩ := ih hpos' hlt h
        refine ⟨hn_pos, hn_lt, ?_⟩
        rw [hexNum_step hacc_pos hd_lt, List.append_assoc] at heq
        simpa using heq
      · simp at h

private theorem parseHexCont_append {acc m : Nat} {xs ys : List UInt8}
    (h : parseHexCont acc xs = some (m, [])) :
    parseHexCont acc (xs ++ ys) = parseHexCont m ys := by
  induction xs generalizing acc with
  | nil =>
    simp [parseHexCont] at h
    subst h
    rfl
  | cons b bs ih =>
    simp only [parseHexCont] at h
    cases hdig : parseHexDigit b with
    | none =>
      rw [hdig] at h
      simp at h
    | some d =>
      rw [hdig] at h
      dsimp only at h
      split at h
      · rename_i hlt
        simp only [List.cons_append, parseHexCont, hdig, hlt, ↓reduceIte]
        exact ih h
      · simp at h

private def parseHexPos : List UInt8 → Option (Nat × List UInt8)
  | [] => none
  | b :: bs =>
    match parseHexDigit b with
    | some d => if 0 < d then parseHexCont d bs else none
    | none => none

private theorem parseHexPos_sound {inp rest : List UInt8} {n : Nat}
    (h : parseHexPos inp = some (n, rest)) :
    0 < n ∧ n < maxChunkSize ∧ inp = hexNum n ++ rest := by
  cases inp with
  | nil => simp [parseHexPos] at h
  | cons b bs =>
    simp only [parseHexPos] at h
    cases hdig : parseHexDigit b with
    | none =>
      rw [hdig] at h
      simp at h
    | some d =>
      rw [hdig] at h
      dsimp only at h
      split at h
      · rename_i hd_pos
        obtain ⟨hd_lt, rfl⟩ := parseHexDigit_sound hdig
        have hd_max : d < maxChunkSize := by
          unfold maxChunkSize
          omega
        obtain ⟨hn_pos, hn_lt, heq⟩ := parseHexCont_sound hd_pos hd_max h
        refine ⟨hn_pos, hn_lt, ?_⟩
        have hhex : hexNum d = [hexDigit d] := by
          rw [hexNum]
          simp only [hd_lt, ↓reduceDIte]
        rw [hhex] at heq
        simpa using heq
      · simp at h

private theorem parseHexPos_append {m : Nat} {xs ys : List UInt8}
    (h : parseHexPos xs = some (m, [])) :
    parseHexPos (xs ++ ys) = parseHexCont m ys := by
  cases xs with
  | nil => simp [parseHexPos] at h
  | cons b bs =>
    simp only [parseHexPos] at h
    cases hdig : parseHexDigit b with
    | none =>
      rw [hdig] at h
      simp at h
    | some d =>
      rw [hdig] at h
      dsimp only at h
      split at h
      · rename_i hd_pos
        simp only [List.cons_append, parseHexPos, hdig, hd_pos, ↓reduceIte]
        exact parseHexCont_append h
      · simp at h

private theorem parseHexPos_hexNum (n : Nat) (hpos : 0 < n) (hlt : n < maxChunkSize) :
    parseHexPos (hexNum n) = some (n, []) := by
  rw [hexNum]
  split
  · rename_i hn16
    simp only [parseHexPos, parseHexDigit_hexDigit hn16, hpos, ↓reduceIte, parseHexCont]
  · rename_i hge16
    have hdiv_pos : 0 < n / 16 := by omega
    have hdiv_max : n / 16 < maxChunkSize := by omega
    have hih := parseHexPos_hexNum (n / 16) hdiv_pos hdiv_max
    rw [parseHexPos_append hih]
    have hmod_lt : n % 16 < 16 := by omega
    have hrec : n / 16 * 16 + n % 16 = n := by omega
    simp only [parseHexCont, parseHexDigit_hexDigit hmod_lt, hrec, hlt, ↓reduceIte]
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

private theorem parseHexPos_hexNum_crlf {n : Nat} (hpos : 0 < n) (hlt : n < maxChunkSize)
    (rest : List UInt8) :
    parseHexPos (hexNum n ++ (13 :: rest)) = some (n, 13 :: rest) := by
  rw [parseHexPos_append (parseHexPos_hexNum n hpos hlt)]
  simp only [parseHexCont, parseHexDigit_13]

private def takeExactAux : Nat → List UInt8 → List UInt8 → Option (List UInt8 × List UInt8)
  | 0, acc, xs => some (acc.reverse, xs)
  | _ + 1, _, [] => none
  | n + 1, acc, x :: xs => takeExactAux n (x :: acc) xs

private def takeExact (n : Nat) (xs : List UInt8) : Option (List UInt8 × List UInt8) :=
  takeExactAux n [] xs

private theorem takeExactAux_sound {n : Nat} {acc xs chunk rest : List UInt8}
    (h : takeExactAux n acc xs = some (chunk, rest)) :
    chunk.length = acc.length + n ∧ acc.reverse ++ xs = chunk ++ rest := by
  induction n generalizing acc xs with
  | zero =>
    simp [takeExactAux] at h
    rcases h with ⟨rfl, rfl⟩
    simp
  | succ n ih =>
    cases xs with
    | nil => simp [takeExactAux] at h
    | cons x xs =>
      simp only [takeExactAux] at h
      obtain ⟨hlen, heq⟩ := ih h
      refine ⟨?_, ?_⟩
      · simp at hlen ⊢
        omega
      · simp at heq
        simpa [List.append_assoc] using heq

private theorem takeExact_sound {n : Nat} {xs chunk rest : List UInt8}
    (h : takeExact n xs = some (chunk, rest)) :
    chunk.length = n ∧ xs = chunk ++ rest := by
  obtain ⟨hlen, heq⟩ := takeExactAux_sound h
  simp at hlen heq
  exact ⟨hlen, heq⟩

private theorem takeExactAux_complete (c rest acc : List UInt8) :
    takeExactAux c.length acc (c ++ rest) = some (acc.reverse ++ c, rest) := by
  induction c generalizing acc with
  | nil =>
    simp [takeExactAux]
  | cons x cs ih =>
    simp only [List.length_cons, List.cons_append, takeExactAux]
    rw [ih (x :: acc)]
    simp [List.append_assoc]

private theorem takeExact_complete (c rest : List UInt8) :
    takeExact c.length (c ++ rest) = some (c, rest) := by
  unfold takeExact
  simpa using takeExactAux_complete c rest []

private def parseOneChunk (inp : List UInt8) : Option (List UInt8 × List UInt8) :=
  match parseHexPos inp with
  | none => none
  | some (len, 13 :: 10 :: afterCrlf1) =>
    match takeExact len afterCrlf1 with
    | none => none
    | some (chunk, 13 :: 10 :: nextInp) => some (chunk, nextInp)
    | some (_, _) => none
  | some (_, _) => none

private theorem parseOneChunk_sound {inp chunk nextInp : List UInt8}
    (h : parseOneChunk inp = some (chunk, nextInp)) :
    0 < chunk.length ∧ chunk.length < 2 ^ 32 ∧
      inp = hexNum chunk.length ++ crlf ++ chunk ++ crlf ++ nextInp := by
  unfold parseOneChunk at h
  split at h
  · simp at h
  · rename_i len afterCrlf1 hHex
    split at h
    · simp at h
    · rename_i chunk' nextInp' hTake
      simp at h
      rcases h with ⟨rfl, rfl⟩
      obtain ⟨hlen_pos, hlen_max, hHexEq⟩ := parseHexPos_sound hHex
      obtain ⟨hchunk_len, hTakeEq⟩ := takeExact_sound hTake
      unfold maxChunkSize at hlen_max
      refine ⟨by omega, by omega, ?_⟩
      rw [hHexEq, hTakeEq, ← hchunk_len]
      simp [crlf, List.append_assoc]
    · simp at h
  · simp at h

private theorem parseOneChunk_lt {inp chunk nextInp : List UInt8}
    (h : parseOneChunk inp = some (chunk, nextInp)) :
    nextInp.length < inp.length := by
  obtain ⟨_, _, hEq⟩ := parseOneChunk_sound h
  have hLen := congrArg List.length hEq
  simp only [crlf, List.length_append, List.length_cons, List.length_nil] at hLen
  omega

private theorem parseOneChunk_complete (c rest : List UInt8)
    (hpos : 0 < c.length) (hlt : c.length < 2 ^ 32) :
    parseOneChunk (hexNum c.length ++ crlf ++ c ++ crlf ++ rest) = some (c, rest) := by
  have hEq : hexNum c.length ++ crlf ++ c ++ crlf ++ rest =
      hexNum c.length ++ (13 :: 10 :: (c ++ (13 :: 10 :: rest))) := by
    simp [crlf, List.append_assoc]
  rw [hEq]
  unfold parseOneChunk
  have hHex := parseHexPos_hexNum_crlf hpos hlt (10 :: (c ++ (13 :: 10 :: rest)))
  simp [hHex, takeExact_complete]

private theorem encodeChunks_append (xs ys : List (List UInt8)) :
    encodeChunks (xs ++ ys) = encodeChunks xs ++ encodeChunks ys := by
  induction xs with
  | nil => simp [encodeChunks]
  | cons c cs ih =>
    simp [encodeChunks, ih, List.append_assoc]

private def parseChunksAux (acc : List (List UInt8)) (inp : List UInt8) :
    Option (T × List UInt8) :=
  match inp with
  | [] => none
  | b :: bs =>
    if b == 48 then
      match bs with
      | 13 :: 10 :: 13 :: 10 :: rest => some (acc.reverse, rest)
      | _ => none
    else
      match hOne : parseOneChunk (b :: bs) with
      | none => none
      | some (chunk, nextInp) =>
        have _hDec : nextInp.length < (b :: bs).length := parseOneChunk_lt hOne
        parseChunksAux (chunk :: acc) nextInp
termination_by inp.length

def parse : List UInt8 → Option (T × List UInt8) :=
  parseChunksAux []

private theorem parseChunksAux_sound_aux (n : Nat) :
    ∀ {inp rest : List UInt8} {acc v : T},
      inp.length ≤ n →
      Valid acc →
      parseChunksAux acc inp = some (v, rest) →
      Valid v ∧ encodeChunks acc.reverse ++ inp = encode v ++ rest := by
  induction n with
  | zero =>
    intro inp rest acc v hlen _ hparse
    cases inp with
    | nil =>
      rw [parseChunksAux] at hparse
      simp at hparse
    | cons _ _ =>
      simp at hlen
  | succ n ih =>
    intro inp rest acc v hlen hvalid hparse
    cases inp with
    | nil =>
      rw [parseChunksAux] at hparse
      simp at hparse
    | cons b bs =>
      unfold parseChunksAux at hparse
      dsimp only at hparse
      split at hparse
      · rename_i hb
        have hb48 : b = 48 := eq_of_beq hb
        subst hb48
        split at hparse
        · rename_i rest'
          simp at hparse
          rcases hparse with ⟨rfl, rfl⟩
          refine ⟨?_, ?_⟩
          · intro c hc
            exact hvalid c (List.mem_reverse.mp hc)
          · simp [encode, crlf, List.append_assoc]
        · simp at hparse
      · split at hparse
        · simp at hparse
        · rename_i chunk nextInp hOne
          obtain ⟨hpos, hlt, hEq⟩ := parseOneChunk_sound hOne
          have hDec : nextInp.length < (b :: bs).length := parseOneChunk_lt hOne
          have hnext_le : nextInp.length ≤ n := by
            simp only [List.length_cons] at hlen hDec
            omega
          have hvalid' : Valid (chunk :: acc) := by
            intro c hc
            cases hc with
            | head => exact ⟨hpos, hlt⟩
            | tail _ hmem => exact hvalid c hmem
          obtain ⟨hv, hrec⟩ := ih hnext_le hvalid' hparse
          refine ⟨hv, ?_⟩
          rw [List.reverse_cons, encodeChunks_append] at hrec
          simp only [encodeChunks, List.append_nil, List.append_assoc] at hrec
          rw [hEq]
          simpa [List.append_assoc] using hrec

theorem parse_sound {inp rest : List UInt8} {v : T}
    (h : parse inp = some (v, rest)) : Valid v ∧ inp = encode v ++ rest := by
  have hvalid : Valid ([] : T) := by
    intro c hc
    cases hc
  obtain ⟨hv, heq⟩ := parseChunksAux_sound_aux inp.length (Nat.le_refl _) hvalid h
  simpa [encodeChunks] using And.intro hv heq

private theorem parseChunksAux_complete (cs : T) (rest : List UInt8) (acc : T) (hv : Valid cs) :
    parseChunksAux acc (encode cs ++ rest) = some (acc.reverse ++ cs, rest) := by
  induction cs generalizing acc with
  | nil =>
    simp only [encode, encodeChunks, crlf, List.nil_append, List.cons_append]
    rw [parseChunksAux]
    simp
  | cons c cs ih =>
    have hc : 0 < c.length ∧ c.length < 2 ^ 32 := hv c (List.mem_cons_self ..)
    have hcs : Valid cs := fun x hx => hv x (List.mem_cons_of_mem _ hx)
    obtain ⟨b, bs, hhex, hbne⟩ := hexNum_head_ne_48 c.length hc.1
    have hEqEnc : encode (c :: cs) ++ rest =
        hexNum c.length ++ crlf ++ c ++ crlf ++ (encode cs ++ rest) := by
      simp [encode, encodeChunks, List.append_assoc]
    have hOneVal : parseOneChunk (encode (c :: cs) ++ rest) = some (c, encode cs ++ rest) := by
      rw [hEqEnc]
      exact parseOneChunk_complete c (encode cs ++ rest) hc.1 hc.2
    have hEqCons : encode (c :: cs) ++ rest =
        b :: (bs ++ crlf ++ c ++ crlf ++ (encode cs ++ rest)) := by
      rw [hEqEnc, hhex]
      simp [List.append_assoc]
    rw [hEqCons] at hOneVal ⊢
    unfold parseChunksAux
    dsimp only
    have hbFalse : (b == 48) = false := by
      cases hbeq : (b == 48)
      · rfl
      · exact absurd (eq_of_beq hbeq) hbne
    split
    · rename_i htrue
      simp [hbFalse] at htrue
    · split
      · rename_i hnone
        rw [hOneVal] at hnone
        simp at hnone
      · rename_i chunk nextInp hsome
        rw [hOneVal] at hsome
        simp only [Option.some.injEq, Prod.mk.injEq] at hsome
        rcases hsome with ⟨rfl, rfl⟩
        rw [ih (c :: acc) hcs]
        simp [List.append_assoc]

theorem parse_complete {v : T} (rest : List UInt8) (hv : Valid v) :
    parse (encode v ++ rest) = some (v, rest) := by
  unfold parse
  simpa using parseChunksAux_complete v rest [] hv

end Submission.Chunked
