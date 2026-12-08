import Bench.Spec.DerTree

namespace Submission.DerTree
open Bench.DerTree

private def splitExactAux : Nat → List UInt8 → List UInt8 → Option (List UInt8 × List UInt8)
  | 0, acc, xs => some (acc.reverse, xs)
  | n + 1, acc, x :: xs => splitExactAux n (x :: acc) xs
  | _ + 1, _, [] => none

private def splitExact (n : Nat) (xs : List UInt8) : Option (List UInt8 × List UInt8) :=
  splitExactAux n [] xs

private theorem splitExactAux_sound : ∀ (n : Nat) (acc xs pre suf : List UInt8),
    splitExactAux n acc xs = some (pre, suf) →
    pre.length = acc.length + n ∧ acc.reverse ++ xs = pre ++ suf
  | 0, acc, xs, pre, suf, h => by
    simp [splitExactAux] at h
    rcases h with ⟨rfl, rfl⟩
    simp
  | n + 1, acc, [], pre, suf, h => by
    simp [splitExactAux] at h
  | n + 1, acc, x :: xs, pre, suf, h => by
    simp [splitExactAux] at h
    have ⟨hlen, heq⟩ := splitExactAux_sound n (x :: acc) xs pre suf h
    simp only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append] at hlen heq
    exact ⟨by omega, heq⟩

private theorem splitExact_sound {n : Nat} {xs pre suf : List UInt8}
    (h : splitExact n xs = some (pre, suf)) :
    pre.length = n ∧ xs = pre ++ suf := by
  have ⟨hlen, heq⟩ := splitExactAux_sound n [] xs pre suf h
  simp at hlen heq
  exact ⟨hlen, heq⟩

private theorem splitExactAux_complete : ∀ (pre acc suf : List UInt8),
    splitExactAux pre.length acc (pre ++ suf) = some (acc.reverse ++ pre, suf)
  | [], acc, suf => by
    simp [splitExactAux]
  | x :: pre, acc, suf => by
    simp only [List.length_cons, List.cons_append, splitExactAux]
    rw [splitExactAux_complete pre (x :: acc) suf]
    simp [List.append_assoc]

private theorem splitExact_complete (pre suf : List UInt8) :
    splitExact pre.length (pre ++ suf) = some (pre, suf) := by
  simpa [splitExact] using splitExactAux_complete pre [] suf

private def parseLen : List UInt8 → Option (Nat × Nat × List UInt8)
  | b0 :: rest =>
    if b0.toNat < 128 then
      some (b0.toNat, 1, rest)
    else if b0 == 0x81 then
      match rest with
      | b1 :: rest' =>
        if 128 ≤ b1.toNat then some (b1.toNat, 2, rest')
        else none
      | _ => none
    else if b0 == 0x82 then
      match rest with
      | b1 :: b2 :: rest' =>
        if 1 ≤ b1.toNat then some (b1.toNat * 256 + b2.toNat, 3, rest')
        else none
      | _ => none
    else if b0 == 0x83 then
      match rest with
      | b1 :: b2 :: b3 :: rest' =>
        if 1 ≤ b1.toNat then
          some ((b1.toNat * 256 + b2.toNat) * 256 + b3.toNat, 4, rest')
        else none
      | _ => none
    else if b0 == 0x84 then
      match rest with
      | b1 :: b2 :: b3 :: b4 :: rest' =>
        if 1 ≤ b1.toNat then
          some (((b1.toNat * 256 + b2.toNat) * 256 + b3.toNat) * 256 + b4.toNat, 5, rest')
        else none
      | _ => none
    else none
  | [] => none

private theorem uint8_ofNat_eq (n : Nat) (b : UInt8) (h : n % 256 = b.toNat) :
    UInt8.ofNat n = b := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  simpa [UInt8.toNat_ofNat] using h

private theorem parseLen_sound {inp rest : List UInt8} {n k : Nat}
    (h : parseLen inp = some (n, k, rest)) :
    n < 2 ^ 32 ∧ inp = encodeLen n ++ rest ∧ k = (encodeLen n).length ∧ 1 ≤ k := by
  match inp with
  | [] => simp [parseLen] at h
  | b0 :: r0 =>
    have hb0 : b0.toNat < 256 := b0.toNat_lt
    unfold parseLen at h
    split at h
    · rename_i hlt
      simp at h
      rcases h with ⟨rfl, rfl, rfl⟩
      refine ⟨by omega, ?_, ?_, by omega⟩
      · simp [encodeLen, hlt]
      · simp [encodeLen, hlt]
    · rename_i hge
      split at h
      · rename_i h81
        have hb0eq : b0 = 0x81 := beq_iff_eq.mp h81
        subst hb0eq
        match r0 with
        | [] => simp at h
        | b1 :: r1 =>
          have hb1 : b1.toNat < 256 := b1.toNat_lt
          simp only at h
          split at h
          · rename_i h128
            simp at h
            rcases h with ⟨rfl, rfl, rfl⟩
            have h1 : ¬ b1.toNat < 128 := by omega
            have h2 : b1.toNat < 2 ^ 8 := by omega
            refine ⟨by omega, ?_, ?_, by omega⟩
            · simp [encodeLen, h1, h2, Bench.be]
            · simp [encodeLen, h1, h2, Bench.be]
          · simp at h
      · split at h
        · rename_i _ h82
          have hb0eq : b0 = 0x82 := beq_iff_eq.mp h82
          subst hb0eq
          match r0 with
          | [] => simp at h
          | [_] => simp at h
          | b1 :: b2 :: r1 =>
            have hb1 : b1.toNat < 256 := b1.toNat_lt
            have hb2 : b2.toNat < 256 := b2.toNat_lt
            simp only at h
            split at h
            · rename_i h1pos
              simp at h
              rcases h with ⟨rfl, rfl, rfl⟩
              have h1 : ¬ b1.toNat * 256 + b2.toNat < 128 := by omega
              have h2 : ¬ b1.toNat * 256 + b2.toNat < 2 ^ 8 := by omega
              have h3 : b1.toNat * 256 + b2.toNat < 2 ^ 16 := by omega
              refine ⟨by omega, ?_, ?_, by omega⟩
              · simp only [encodeLen, h1, h2, h3, ↓reduceIte, Bench.be, List.cons_append,
                  List.nil_append, List.cons.injEq, and_true, true_and]
                exact ⟨(uint8_ofNat_eq _ b1 (by omega)).symm,
                  (uint8_ofNat_eq _ b2 (by omega)).symm⟩
              · simp [encodeLen, h1, h2, h3, Bench.be]
            · simp at h
        · split at h
          · rename_i _ _ h83
            have hb0eq : b0 = 0x83 := beq_iff_eq.mp h83
            subst hb0eq
            match r0 with
            | [] => simp at h
            | [_] => simp at h
            | [_, _] => simp at h
            | b1 :: b2 :: b3 :: r1 =>
              have hb1 : b1.toNat < 256 := b1.toNat_lt
              have hb2 : b2.toNat < 256 := b2.toNat_lt
              have hb3 : b3.toNat < 256 := b3.toNat_lt
              simp only at h
              split at h
              · rename_i h1pos
                simp at h
                rcases h with ⟨rfl, rfl, rfl⟩
                have h1 : ¬ (b1.toNat * 256 + b2.toNat) * 256 + b3.toNat < 128 := by omega
                have h2 : ¬ (b1.toNat * 256 + b2.toNat) * 256 + b3.toNat < 2 ^ 8 := by omega
                have h3 : ¬ (b1.toNat * 256 + b2.toNat) * 256 + b3.toNat < 2 ^ 16 := by omega
                have h4 : (b1.toNat * 256 + b2.toNat) * 256 + b3.toNat < 2 ^ 24 := by omega
                refine ⟨by omega, ?_, ?_, by omega⟩
                · simp only [encodeLen, h1, h2, h3, h4, ↓reduceIte, Bench.be, List.cons_append,
                    List.nil_append, List.cons.injEq, and_true, true_and]
                  exact ⟨(uint8_ofNat_eq _ b1 (by omega)).symm,
                    (uint8_ofNat_eq _ b2 (by omega)).symm,
                    (uint8_ofNat_eq _ b3 (by omega)).symm⟩
                · simp [encodeLen, h1, h2, h3, h4, Bench.be]
              · simp at h
          · split at h
            · rename_i _ _ _ h84
              have hb0eq : b0 = 0x84 := beq_iff_eq.mp h84
              subst hb0eq
              match r0 with
              | [] => simp at h
              | [_] => simp at h
              | [_, _] => simp at h
              | [_, _, _] => simp at h
              | b1 :: b2 :: b3 :: b4 :: r1 =>
                have hb1 : b1.toNat < 256 := b1.toNat_lt
                have hb2 : b2.toNat < 256 := b2.toNat_lt
                have hb3 : b3.toNat < 256 := b3.toNat_lt
                have hb4 : b4.toNat < 256 := b4.toNat_lt
                simp only at h
                split at h
                · rename_i h1pos
                  simp at h
                  rcases h with ⟨rfl, rfl, rfl⟩
                  have h1 : ¬ ((b1.toNat * 256 + b2.toNat) * 256 + b3.toNat) * 256 + b4.toNat < 128 := by omega
                  have h2 : ¬ ((b1.toNat * 256 + b2.toNat) * 256 + b3.toNat) * 256 + b4.toNat < 2 ^ 8 := by omega
                  have h3 : ¬ ((b1.toNat * 256 + b2.toNat) * 256 + b3.toNat) * 256 + b4.toNat < 2 ^ 16 := by omega
                  have h4 : ¬ ((b1.toNat * 256 + b2.toNat) * 256 + b3.toNat) * 256 + b4.toNat < 2 ^ 24 := by omega
                  refine ⟨by omega, ?_, ?_, by omega⟩
                  · simp only [encodeLen, h1, h2, h3, h4, ↓reduceIte, Bench.be, List.cons_append,
                      List.nil_append, List.cons.injEq, and_true, true_and]
                    exact ⟨(uint8_ofNat_eq _ b1 (by omega)).symm,
                      (uint8_ofNat_eq _ b2 (by omega)).symm,
                      (uint8_ofNat_eq _ b3 (by omega)).symm,
                      (uint8_ofNat_eq _ b4 (by omega)).symm⟩
                  · simp [encodeLen, h1, h2, h3, h4, Bench.be]
                · simp at h
            · simp at h

private theorem parseLen_complete {n : Nat} (hn : n < 2 ^ 32) (rest : List UInt8) :
    parseLen (encodeLen n ++ rest) = some (n, (encodeLen n).length, rest) := by
  unfold encodeLen
  split
  · rename_i h1
    simp [parseLen]
    have : n % 256 = n := by omega
    rw [this]
    simp [h1]
  · split
    · rename_i h1 h2
      simp [parseLen, Bench.be]
      have : n % 256 = n := by omega
      rw [this]
      have hge : 128 ≤ n := by omega
      simp [hge]
      omega
    · split
      · rename_i h1 h2 h3
        simp [parseLen, Bench.be]
        have hpos : 1 ≤ n / 256 % 256 := by omega
        have heq : n / 256 % 256 * 256 + n % 256 = n := by omega
        simp [hpos, heq]
      · split
        · rename_i h1 h2 h3 h4
          simp [parseLen, Bench.be]
          have hpos : 1 ≤ n / 256 / 256 % 256 := by omega
          have heq : (n / 256 / 256 % 256 * 256 + n / 256 % 256) * 256 + n % 256 = n := by omega
          simp [hpos, heq]
        · rename_i h1 h2 h3 h4
          simp [parseLen, Bench.be]
          have hpos : 1 ≤ n / 256 / 256 / 256 % 256 := by omega
          have heq : ((n / 256 / 256 / 256 % 256 * 256 + n / 256 / 256 % 256) * 256 +
              n / 256 % 256) * 256 + n % 256 = n := by omega
          simp [hpos, heq]

private theorem encodeLen_length_pos (n : Nat) : 1 ≤ (encodeLen n).length := by
  unfold encodeLen
  split
  · simp
  · split
    · simp [Bench.be]
    · split
      · simp [Bench.be]
      · split
        · simp [Bench.be]
        · simp [Bench.be]

private theorem encode_length_ge_two (v : Node) : 2 ≤ (encode v).length := by
  cases v with
  | prim t c =>
    simp [encode]
    have := encodeLen_length_pos c.length
    omega
  | cons t cs =>
    simp [encode]
    have := encodeLen_length_pos (encodeList cs).length
    omega

private inductive Mode where
  | parse
  | finish (v : Node)

private abbrev Frame := UInt8 × Nat × List Node

private def stackBudget : List Frame → Nat
  | [] => 0
  | (_, outerRem, _) :: rest => outerRem + stackBudget rest

private def modeTag : Mode → Nat
  | .parse => 0
  | .finish _ => 1

private def runLoop (mode : Mode) (rem : Nat) (stack : List Frame) (inp : List UInt8) :
    Option (Node × List UInt8) :=
  match mode with
  | .finish v =>
    match stack with
    | [] => some (v, inp)
    | (t, outerRem, acc) :: stack' =>
      if rem = 0 then
        runLoop (.finish (.cons t (v :: acc).reverse)) outerRem stack' inp
      else
        runLoop .parse rem ((t, outerRem, v :: acc) :: stack') inp
  | .parse =>
    match inp with
    | [] => none
    | t :: rest0 =>
      if t.toNat % 32 = 31 then none
      else
        match parseLen rest0 with
        | none => none
        | some (len, k, rest1) =>
          if 1 ≤ k ∧ 1 + k + len ≤ rem then
            let afterRem := rem - (1 + k + len)
            if t.toNat / 32 % 2 = 0 then
              match splitExact len rest1 with
              | none => none
              | some (c, rest2) =>
                runLoop (.finish (.prim t c)) afterRem stack rest2
            else
              if len = 0 then
                runLoop (.finish (.cons t [])) afterRem stack rest1
              else
                runLoop .parse len ((t, afterRem, []) :: stack) rest1
          else none
termination_by (rem + stackBudget stack, 2 * stack.length + modeTag mode)
decreasing_by
  · rename_i hrem; subst hrem; simp only [stackBudget, Nat.zero_add]; right; simp [modeTag]
  · right; simp [modeTag]
  · left; omega
  · left; omega
  · left; simp [stackBudget]; omega

private def FinishSpec (v : Node) (rem : Nat) (stack : List Frame) (inp : List UInt8)
    (res : Node) (rest : List UInt8) : Prop :=
  match stack with
  | [] => res = v ∧ inp = rest
  | (t, outerRem, acc) :: stack' =>
    ∃ cs rest1,
      ValidList cs ∧
      inp = encodeList cs ++ rest1 ∧
      (encodeList cs).length = rem ∧
      FinishSpec (.cons t (acc.reverse ++ v :: cs)) outerRem stack' rest1 res rest

private def ParseSpec (rem : Nat) (stack : List Frame) (inp : List UInt8)
    (res : Node) (rest : List UInt8) : Prop :=
  ∃ v rest0,
    ValidNode v ∧
    inp = encode v ++ rest0 ∧
    (encode v).length ≤ rem ∧
    FinishSpec v (rem - (encode v).length) stack rest0 res rest

private def RunSpec (mode : Mode) (rem : Nat) (stack : List Frame) (inp : List UInt8)
    (res : Node) (rest : List UInt8) : Prop :=
  match mode with
  | .parse => ParseSpec rem stack inp res rest
  | .finish v => FinishSpec v rem stack inp res rest

private theorem runLoop_sound :
    ∀ (mode : Mode) (rem : Nat) (stack : List Frame) (inp : List UInt8)
      {res : Node} {rest : List UInt8},
      runLoop mode rem stack inp = some (res, rest) →
      RunSpec mode rem stack inp res rest
  | .finish v, rem, [], inp, res, rest, h => by
    rw [runLoop] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  | .finish v, rem, (t, outerRem, acc) :: stack', inp, res, rest, h => by
    rw [runLoop] at h
    simp only [RunSpec, FinishSpec]
    split at h
    · rename_i hrem0
      have ih := runLoop_sound (.finish (.cons t (v :: acc).reverse)) outerRem stack' inp h
      simp only [RunSpec] at ih
      refine ⟨[], inp, trivial, by simp [encodeList], by simp [encodeList, hrem0], ?_⟩
      simpa [List.reverse_cons] using ih
    · rename_i hremne
      have ih := runLoop_sound .parse rem ((t, outerRem, v :: acc) :: stack') inp h
      simp only [RunSpec, ParseSpec, FinishSpec] at ih
      rcases ih with ⟨v2, rest0, hv2, hinp, hlen2, cs', rest1, hcs', hrest0, hcs'len, hfin⟩
      refine ⟨v2 :: cs', rest1, ⟨hv2, hcs'⟩, ?_, ?_, ?_⟩
      · simp [encodeList, hinp, hrest0, List.append_assoc]
      · simp [encodeList, hcs'len]
        omega
      · simpa [List.reverse_cons, List.append_assoc] using hfin
  | .parse, rem, stack, [], res, rest, h => by
    rw [runLoop] at h
    simp at h
  | .parse, rem, stack, t :: rest0, res, rest, h => by
    rw [runLoop] at h
    simp only [RunSpec, ParseSpec]
    split at h
    · simp at h
    · rename_i ht31
      cases hplen : parseLen rest0 with
      | none => simp [hplen] at h
      | some p =>
        rcases p with ⟨len, k, rest1⟩
        simp only [hplen] at h
        have ⟨hlen32, hrest0, hklen, hk1⟩ := parseLen_sound hplen
        split at h
        · rename_i hbound
          have hrem_ok : 1 + k + len ≤ rem := hbound.2
          split at h
          · rename_i hprim
            cases hsp : splitExact len rest1 with
            | none => simp [hsp] at h
            | some q =>
              rcases q with ⟨c, rest2⟩
              simp only [hsp] at h
              have ⟨hclen, hrest1⟩ := splitExact_sound hsp
              have ih := runLoop_sound (.finish (.prim t c)) (rem - (1 + k + len)) stack rest2 h
              simp only [RunSpec] at ih
              have henclen : (encode (.prim t c)).length = 1 + k + len := by
                simp [encode, hclen, hklen]
                omega
              refine ⟨.prim t c, rest2, ⟨ht31, hprim, by omega⟩, ?_, by omega, ?_⟩
              · simp [encode, hrest0, hrest1, hclen, List.append_assoc]
              · simpa [henclen] using ih
          · rename_i hcons_ne
            have hcons : t.toNat / 32 % 2 = 1 := by omega
            split at h
            · rename_i hlen0
              have ih := runLoop_sound (.finish (.cons t [])) (rem - (1 + k + len)) stack rest1 h
              simp only [RunSpec] at ih
              have henclen : (encode (.cons t [])).length = 1 + k + len := by
                simp [encode, encodeList, hlen0, hklen]
                omega
              refine ⟨.cons t [], rest1, ⟨ht31, hcons, by simp [encodeList], trivial⟩, ?_, by omega, ?_⟩
              · simp [encode, encodeList, hrest0, hlen0]
              · simpa [henclen] using ih
            · rename_i hlen_ne
              have ih := runLoop_sound .parse len ((t, rem - (1 + k + len), []) :: stack) rest1 h
              simp only [RunSpec, ParseSpec, FinishSpec] at ih
              rcases ih with ⟨v1, rest_a, hv1, hrest1, hlen1, cs_more, rest2, hcs_more, hrest_a, hcs_len, hfin⟩
              have henc_cs : (encodeList (v1 :: cs_more)).length = len := by
                simp [encodeList, hcs_len]
                omega
              have henclen : (encode (.cons t (v1 :: cs_more))).length = 1 + k + len := by
                simp [encode, henc_cs, hklen]
                omega
              refine ⟨.cons t (v1 :: cs_more), rest2,
                ⟨ht31, hcons, by omega, ⟨hv1, hcs_more⟩⟩, ?_, by omega, ?_⟩
              · rw [hrest0, hrest1, hrest_a]
                simp only [encode, henc_cs]
                simp only [encodeList, List.cons_append, List.append_assoc]
              · simpa [henclen] using hfin
        · simp at h
termination_by mode rem stack _ => (rem + stackBudget stack, 2 * stack.length + modeTag mode)
decreasing_by
  · rename_i hrem0; subst hrem0; simp only [stackBudget, Nat.zero_add]; right; simp [modeTag]
  · right; simp [modeTag]
  · left; omega
  · left; omega
  · left; simp [stackBudget]; omega

mutual
private theorem runLoop_parse_complete :
    ∀ (v : Node), ValidNode v →
    ∀ (rem : Nat) (stack : List Frame) (rest : List UInt8),
    (encode v).length ≤ rem →
    runLoop .parse rem stack (encode v ++ rest) =
      runLoop (.finish v) (rem - (encode v).length) stack rest
  | .prim t c, hv, rem, stack, rest, hlen => by
    rcases hv with ⟨ht31, hprim, hclen⟩
    have hk1 : 1 ≤ (encodeLen c.length).length := encodeLen_length_pos c.length
    have heq : 1 + (encodeLen c.length).length + c.length = (encode (.prim t c)).length := by
      simp [encode]
      omega
    have hbound : 1 ≤ (encodeLen c.length).length ∧
        1 + (encodeLen c.length).length + c.length ≤ rem := ⟨hk1, by omega⟩
    conv =>
      lhs
      simp only [encode, List.cons_append, List.append_assoc]
      rw [runLoop]
      simp only [ht31, ↓reduceIte]
      rw [parseLen_complete hclen (c ++ rest)]
      simp only [hbound, and_self, ↓reduceIte, hprim]
      rw [splitExact_complete c rest]
    rw [heq]
  | .cons t [], hv, rem, stack, rest, hlen => by
    rcases hv with ⟨ht31, hcons, hlen32, _⟩
    have h0lt : (0 : Nat) < 2 ^ 32 := by omega
    have hk1 : 1 ≤ (encodeLen 0).length := encodeLen_length_pos 0
    have heq : 1 + (encodeLen 0).length + 0 = (encode (.cons t [])).length := by
      simp [encode, encodeList]
      omega
    have hbound : 1 ≤ (encodeLen 0).length ∧ 1 + (encodeLen 0).length + 0 ≤ rem :=
      ⟨hk1, by omega⟩
    have hne0 : ¬ t.toNat / 32 % 2 = 0 := by omega
    conv =>
      lhs
      simp only [encode, encodeList, List.cons_append, List.append_assoc, List.nil_append,
        List.length_nil]
      rw [runLoop]
      simp only [ht31, ↓reduceIte]
      rw [parseLen_complete h0lt rest]
      simp only [hbound, and_self, ↓reduceIte, hne0]
    rw [heq]
  | .cons t (v1 :: cs'), hv, rem, stack, rest, hlen => by
    rcases hv with ⟨ht31, hcons, hlen32, ⟨hv1, hcs'⟩⟩
    have hk1 : 1 ≤ (encodeLen (encodeList (v1 :: cs')).length).length :=
      encodeLen_length_pos (encodeList (v1 :: cs')).length
    have heq : 1 + (encodeLen (encodeList (v1 :: cs')).length).length +
        (encodeList (v1 :: cs')).length = (encode (.cons t (v1 :: cs'))).length := by
      simp [encode]
      omega
    have hbound : 1 ≤ (encodeLen (encodeList (v1 :: cs')).length).length ∧
        1 + (encodeLen (encodeList (v1 :: cs')).length).length +
          (encodeList (v1 :: cs')).length ≤ rem := ⟨hk1, by omega⟩
    have hne0 : ¬ t.toNat / 32 % 2 = 0 := by omega
    have hv1len : 2 ≤ (encode v1).length := encode_length_ge_two v1
    have hcs_pos : ¬ (encodeList (v1 :: cs')).length = 0 := by
      simp only [encodeList, List.length_append]
      omega
    conv =>
      lhs
      simp only [encode, List.cons_append, List.append_assoc]
      rw [runLoop]
      simp only [ht31, ↓reduceIte]
      rw [parseLen_complete hlen32 (encodeList (v1 :: cs') ++ rest)]
      simp only [hbound, ↓reduceIte, hne0, hcs_pos]
    rw [heq]
    simp only [encodeList, List.append_assoc]
    have hle1 : (encode v1).length ≤ (encode v1 ++ encodeList cs').length := by simp
    rw [runLoop_parse_complete v1 hv1 (encode v1 ++ encodeList cs').length
        ((t, rem - (encode (.cons t (v1 :: cs'))).length, []) :: stack)
        (encodeList cs' ++ rest) hle1]
    have hsub : (encode v1 ++ encodeList cs').length - (encode v1).length =
        (encodeList cs').length := by simp
    rw [hsub]
    have hlist := runLoop_list_complete cs' hcs' v1 t
      (rem - (encode (.cons t (v1 :: cs'))).length) [] stack rest
    simpa using hlist

private theorem runLoop_list_complete :
    ∀ (cs : List Node), ValidList cs →
    ∀ (v : Node) (t : UInt8) (outerRem : Nat) (acc : List Node)
      (stack : List Frame) (rest : List UInt8),
    runLoop (.finish v) (encodeList cs).length ((t, outerRem, acc) :: stack)
      (encodeList cs ++ rest) =
      runLoop (.finish (.cons t (acc.reverse ++ v :: cs))) outerRem stack rest
  | [], _, v, t, outerRem, acc, stack, rest => by
    conv =>
      lhs
      rw [runLoop]
      simp [encodeList, List.reverse_cons]
  | v2 :: cs', hcs, v, t, outerRem, acc, stack, rest => by
    rcases hcs with ⟨hv2, hcs'⟩
    have hv2len : 2 ≤ (encode v2).length := encode_length_ge_two v2
    have hpos : ¬ (encodeList (v2 :: cs')).length = 0 := by
      simp only [encodeList, List.length_append]
      omega
    conv =>
      lhs
      rw [runLoop]
      simp only [hpos, ↓reduceIte]
    simp only [encodeList, List.append_assoc]
    have hle2 : (encode v2).length ≤ (encode v2 ++ encodeList cs').length := by simp
    rw [runLoop_parse_complete v2 hv2 (encode v2 ++ encodeList cs').length
        ((t, outerRem, v :: acc) :: stack) (encodeList cs' ++ rest) hle2]
    have hsub : (encode v2 ++ encodeList cs').length - (encode v2).length =
        (encodeList cs').length := by simp
    rw [hsub]
    have ih := runLoop_list_complete cs' hcs' v2 t outerRem (v :: acc) stack rest
    simpa [List.reverse_cons, List.append_assoc] using ih
end

def parse : List UInt8 → Option (T × List UInt8) :=
  fun inp => runLoop .parse inp.length [] inp

theorem parse_sound {inp rest : List UInt8} {v : T}
    (h : parse inp = some (v, rest)) : Valid v ∧ inp = encode v ++ rest := by
  have hs := runLoop_sound .parse inp.length [] inp h
  simp only [RunSpec, ParseSpec, FinishSpec] at hs
  rcases hs with ⟨v0, rest0, hv0, hinp, _, rfl, rfl⟩
  exact ⟨hv0, hinp⟩

theorem parse_complete {v : T} (rest : List UInt8) (hv : Valid v) :
    parse (encode v ++ rest) = some (v, rest) := by
  unfold parse
  have hle : (encode v).length ≤ (encode v ++ rest).length := by simp
  rw [runLoop_parse_complete v hv (encode v ++ rest).length [] rest hle]
  rw [runLoop]

end Submission.DerTree
