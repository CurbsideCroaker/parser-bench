import Bench.Spec.Chunked

namespace Submission.Chunked
open Bench.Chunked

private def frame (c : List UInt8) : List UInt8 :=
  hexNum c.length ++ crlf ++ c ++ crlf

private theorem encode_nil : encode [] = frame [] := by
  have hz : hexNum 0 = [48] := by rw [hexNum]; rfl
  simp [encode, encodeChunks, frame, hz]

private theorem encode_cons (c : List UInt8) (cs : T) :
    encode (c :: cs) = frame c ++ encode cs := by
  simp [encode, encodeChunks, frame, List.append_assoc]

-- Saturating the accumulator bounds arithmetic even on malformed headers.
private def nextDigit (n : Nat) (b : UInt8) : Nat :=
  min (16 * n + (if b.toNat < 97 then b.toNat - 48 else b.toNat - 87)) (2^32)

private def sizeGuess (inp : List UInt8) : Nat :=
  (inp.takeWhile (· != 13)).foldl nextDigit 0

private theorem digit_facts (d : Nat) (hd : d < 16) :
    (hexDigit d != 13) = true ∧
    (if (hexDigit d).toNat < 97 then (hexDigit d).toNat - 48
     else (hexDigit d).toNat - 87) = d := by
  have hval : (hexDigit d).toNat = (if d < 10 then 48 + d else 87 + d) := by
    unfold hexDigit
    split <;> rw [UInt8.toNat_ofNat'] <;> apply Nat.mod_eq_of_lt <;> omega
  constructor
  · apply bne_iff_ne.mpr
    intro he
    rw [he] at hval
    change 13 = _ at hval
    split at hval <;> omega
  · rw [hval]
    split <;> split <;> omega

private theorem hex_no_cr (n : Nat) : ∀ b ∈ hexNum n, (b != 13) = true := by
  rw [hexNum]
  split
  · intro b hb
    simp only [List.mem_singleton] at hb
    subst b
    exact (digit_facts _ (by assumption)).1
  · intro b hb
    simp only [List.mem_append, List.mem_singleton] at hb
    rcases hb with hb | rfl
    · exact hex_no_cr _ _ hb
    · exact (digit_facts _ (Nat.mod_lt _ (by decide))).1
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

private theorem fold_hex (n : Nat) (hn : n < 2^32) :
    (hexNum n).foldl nextDigit 0 = n := by
  rw [hexNum]
  split
  · simp [nextDigit, (digit_facts n (by assumption)).2, Nat.le_of_lt hn]
  · rw [List.foldl_append, fold_hex (n / 16) (by omega)]
    simp only [List.foldl_cons, List.foldl_nil, nextDigit,
      (digit_facts _ (Nat.mod_lt n (by decide : 0 < 16))).2]
    have he := Nat.mod_add_div n 16
    omega
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

private theorem guess_frame (c tail : List UInt8) (hn : c.length < 2^32) :
    sizeGuess (frame c ++ tail) = c.length := by
  simp only [sizeGuess, frame, List.append_assoc]
  rw [List.takeWhile_append_of_pos (hex_no_cr _)]
  simpa [crlf, List.takeWhile_cons] using fold_hex c.length hn

private def strip (pre inp : List UInt8) : Option (List UInt8) :=
  if inp.take pre.length = pre then some (inp.drop pre.length) else none

private theorem strip_sound {pre inp tail : List UInt8} (h : strip pre inp = some tail) :
    inp = pre ++ tail := by
  unfold strip at h
  split at h
  · rename_i he
    cases h
    simpa only [he] using (List.take_append_drop pre.length inp).symm
  · contradiction

private theorem strip_complete (pre tail : List UInt8) : strip pre (pre ++ tail) = some tail := by
  simp [strip]

private def readFrame (inp : List UInt8) : Option (List UInt8 × List UInt8) := do
  let n := sizeGuess inp
  if n < 2^32 then
    let data ← strip (hexNum n ++ crlf) inp
    let c := data.take n
    if c.length = n then
      let tail ← strip crlf (data.drop n)
      return (c, tail)
    else none
  else none

private theorem read_sound {inp c tail : List UInt8} (h : readFrame inp = some (c, tail)) :
    c.length < 2^32 ∧ inp = frame c ++ tail := by
  unfold readFrame at h
  dsimp only at h
  split at h <;> try contradiction
  rename_i hn
  cases hd : strip (hexNum (sizeGuess inp) ++ crlf) inp with
  | none => simp [hd] at h
  | some data =>
    simp only [hd, Bind.bind, Option.bind] at h
    split at h <;> try contradiction
    rename_i hc
    cases ht : strip crlf (data.drop (sizeGuess inp)) with
    | none => simp [ht] at h
    | some t =>
      simp [ht] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨by omega, ?_⟩
      calc
        inp = (hexNum (sizeGuess inp) ++ crlf) ++ data := strip_sound hd
        _ = (hexNum (sizeGuess inp) ++ crlf) ++
            (data.take (sizeGuess inp) ++ (crlf ++ t)) := by
          rw [← strip_sound ht, List.take_append_drop]
        _ = _ := by simp [frame, hc, List.append_assoc]

private theorem read_complete (c tail : List UInt8) (hn : c.length < 2^32) :
    readFrame (frame c ++ tail) = some (c, tail) := by
  simp only [readFrame, guess_frame c tail hn, ite_eq_left hn]
  unfold frame
  rw [List.append_assoc, List.append_assoc, strip_complete]
  simp [strip_complete]

private theorem frame_shorter {inp c tail : List UInt8} (h : readFrame inp = some (c, tail)) :
    tail.length < inp.length := by
  rw [(read_sound h).2]
  simp [frame, crlf, List.length_append] <;> omega

private def loop (inp : List UInt8) (acc : T) : Option (T × List UInt8) :=
  match _h : readFrame inp with
  | none => none
  | some ([], tail) => some (acc.reverse, tail)
  | some (b :: bs, tail) => loop tail ((b :: bs) :: acc)
termination_by inp.length
decreasing_by apply frame_shorter <;> assumption

def parse (inp : List UInt8) : Option (T × List UInt8) := loop inp []

private theorem loop_sound {inp rest : List UInt8} {acc v : T}
    (h : loop inp acc = some (v, rest)) :
    ∃ cs, Valid cs ∧ inp = encode cs ++ rest ∧ v = acc.reverse ++ cs := by
  rw [loop] at h
  split at h
  · contradiction
  · rename_i tail hr
    cases h
    exact ⟨[], by simp [Valid], by simpa [encode_nil] using (read_sound hr).2, by simp⟩
  · rename_i b bs tail hr
    obtain ⟨cs, hv, he, ha⟩ := loop_sound h
    obtain ⟨hlt, hi⟩ := read_sound hr
    refine ⟨(b :: bs) :: cs, ?_, ?_, ?_⟩
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ⟨by simp, hlt⟩
      · exact hv c hc
    · rw [hi, he, encode_cons, List.append_assoc]
    · simpa [List.reverse_cons, List.append_assoc] using ha
termination_by inp.length
decreasing_by apply frame_shorter <;> assumption

theorem parse_sound {inp rest : List UInt8} {v : T}
    (h : parse inp = some (v, rest)) : Valid v ∧ inp = encode v ++ rest := by
  obtain ⟨cs, hv, he, ha⟩ := loop_sound (acc := []) h
  simp only [List.reverse_nil, List.nil_append] at ha
  subst v
  exact ⟨hv, he⟩

private theorem loop_complete (cs : T) (acc : T) (rest : List UInt8) (hv : Valid cs) :
    loop (encode cs ++ rest) acc = some (acc.reverse ++ cs, rest) := by
  induction cs generalizing acc with
  | nil =>
    rw [encode_nil, loop]
    split <;> rename_i hr <;> rw [read_complete [] rest (by decide)] at hr <;> cases hr
    simp
  | cons c cs ih =>
    obtain ⟨hp, hlt⟩ := hv c (by simp)
    cases c with
    | nil => simp at hp
    | cons b bs =>
      rw [encode_cons, List.append_assoc, loop]
      split <;> rename_i hr <;> rw [read_complete _ _ hlt] at hr <;> cases hr
      rw [ih _ (fun x hx => hv x (by simp [hx]))]
      simp [List.reverse_cons, List.append_assoc]

theorem parse_complete {v : T} (rest : List UInt8) (hv : Valid v) :
    parse (encode v ++ rest) = some (v, rest) := by
  simpa [parse] using loop_complete v [] rest hv

end Submission.Chunked
