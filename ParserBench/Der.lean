/-
A verified parser for one ASN.1 DER tag-length-value (TLV) element.

DER is the encoding behind X.509 certificates and ECDSA/RSA signatures.
Its defining property is that every value has exactly one valid encoding.
Parsers that accept more than that (non-minimal lengths, the BER
indefinite form, long form for short lengths) have caused signature
malleability and certificate-confusion bugs.

Scope of this file
* identifier: one byte, low-tag-number form (tag number 0..30);
  the high-tag-number form (low five bits all set) is rejected
* length: definite form only, short form for 0..127, long form with
  1 to 4 length bytes, minimal (no leading zero byte, long form only
  when the length is at least 128); so lengths up to 2^32 - 1
* contents: the given number of bytes, not interpreted

Main results
* `parse_sound`      a successful parse is exactly `encode v ++ rest`
* `parse_encode`     parsing an encoding gives back the value (round trip)
* `encode_injective` different values have different encodings
* `non_malleable`    two inputs that parse completely to the same value
                     are the same bytes
* `parse_consumed`   the parser never claims more bytes than it was given
-/

namespace ParserBench.Der

/-! ### Values and encoding -/

/-- A TLV element: identifier byte and contents. -/
structure Tlv where
  tag : UInt8
  contents : List UInt8
deriving Repr, DecidableEq

/-- An identifier byte in low-tag-number form (tag number is not 31). -/
def tagOk (t : UInt8) : Bool := t.toNat % 32 != 31

/-- Lengths this parser supports: below 2^32. -/
def maxLen : Nat := 4294967296

/-- The unique DER encoding of a length below 2^32. -/
def encodeLen (n : Nat) : List UInt8 :=
  if n < 128 then [UInt8.ofNat n]
  else if n < 256 then [0x81, UInt8.ofNat n]
  else if n < 65536 then [0x82, UInt8.ofNat (n / 256), UInt8.ofNat n]
  else if n < 16777216 then
    [0x83, UInt8.ofNat (n / 65536), UInt8.ofNat (n / 256), UInt8.ofNat n]
  else
    [0x84, UInt8.ofNat (n / 16777216), UInt8.ofNat (n / 65536), UInt8.ofNat (n / 256),
      UInt8.ofNat n]

/-- Encode one element. -/
def encode (v : Tlv) : List UInt8 :=
  v.tag :: (encodeLen v.contents.length ++ v.contents)

/-- A value is encodable when its tag is in low-tag-number form and its
contents are shorter than 2^32 bytes. -/
def Valid (v : Tlv) : Prop := tagOk v.tag = true ∧ v.contents.length < maxLen

/-! ### Parsing -/

/-- Decode a DER length. Rejects the indefinite form (0x80), the reserved
byte 0xFF, more than four length bytes, and every non-minimal form. -/
def decodeLen : List UInt8 → Option (Nat × List UInt8)
  | b :: rest =>
    if b.toNat < 128 then some (b.toNat, rest)
    else if b.toNat = 0x81 then
      match rest with
      | x :: r => if 128 ≤ x.toNat then some (x.toNat, r) else none
      | _ => none
    else if b.toNat = 0x82 then
      match rest with
      | x :: y :: r => if x.toNat ≠ 0 then some (x.toNat * 256 + y.toNat, r) else none
      | _ => none
    else if b.toNat = 0x83 then
      match rest with
      | x :: y :: z :: r =>
        if x.toNat ≠ 0 then some (x.toNat * 65536 + y.toNat * 256 + z.toNat, r) else none
      | _ => none
    else if b.toNat = 0x84 then
      match rest with
      | x :: y :: z :: w :: r =>
        if x.toNat ≠ 0 then
          some (x.toNat * 16777216 + y.toNat * 65536 + z.toNat * 256 + w.toNat, r)
        else none
      | _ => none
    else none
  | [] => none

/-- Parse one element from the front of the input; return it and the rest. -/
def parse : List UInt8 → Option (Tlv × List UInt8)
  | t :: rest =>
    if tagOk t then
      match decodeLen rest with
      | some (n, r) =>
        if n ≤ r.length then some (⟨t, r.take n⟩, r.drop n) else none
      | none => none
    else none
  | [] => none

/-! ### Byte arithmetic helpers -/

theorem toNat_ofNat (n : Nat) : (UInt8.ofNat n).toNat = n % 256 := by
  simp [UInt8.toNat_ofNat']

theorem ofNat_toNat (b : UInt8) : UInt8.ofNat b.toNat = b := by
  apply UInt8.toNat_inj.mp
  rw [toNat_ofNat]
  have := b.toNat_lt
  omega

theorem eq_ofNat {b : UInt8} {n : Nat} (h : b.toNat = n % 256) : b = UInt8.ofNat n := by
  apply UInt8.toNat_inj.mp
  rw [toNat_ofNat, h]

/-! ### Length: soundness and round trip -/

theorem decodeLen_sound {inp rest : List UInt8} {n : Nat}
    (h : decodeLen inp = some (n, rest)) : n < maxLen ∧ inp = encodeLen n ++ rest := by
  match inp with
  | [] => simp [decodeLen] at h
  | b :: tl =>
    have hb := b.toNat_lt
    unfold decodeLen at h
    by_cases h0 : b.toNat < 128
    · simp only [h0, ite_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨by simp [maxLen]; omega, ?_⟩
      simp only [encodeLen, h0, ite_true, List.singleton_append, ofNat_toNat]
    · simp only [h0, ite_false] at h
      by_cases h1 : b.toNat = 0x81
      · simp only [h1, ite_true] at h
        match tl, h with
        | x :: r, h =>
          have hx := x.toNat_lt
          by_cases hx1 : 128 ≤ x.toNat
          · simp only [hx1, ite_true, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            refine ⟨by simp [maxLen]; omega, ?_⟩
            have hb' : b = 0x81 := UInt8.toNat_inj.mp (by simp [h1])
            simp only [encodeLen, show ¬ x.toNat < 128 by omega, ite_false,
              show x.toNat < 256 by omega, ite_true, hb', List.cons_append, List.nil_append,
              ofNat_toNat]
          · simp [hx1] at h
        | [], h => simp at h
      · simp only [h1, ite_false] at h
        by_cases h2 : b.toNat = 0x82
        · simp only [h2, ite_true] at h
          match tl, h with
          | x :: y :: r, h =>
            have hx := x.toNat_lt
            have hy := y.toNat_lt
            by_cases hx0 : x.toNat ≠ 0
            · simp only [hx0, ite_true, Option.some.injEq, Prod.mk.injEq, ne_eq,
                not_false_eq_true] at h
              obtain ⟨rfl, rfl⟩ := h
              refine ⟨by simp [maxLen]; omega, ?_⟩
              have hb' : b = 0x82 := UInt8.toNat_inj.mp (by simp [h2])
              simp only [encodeLen, show ¬ x.toNat * 256 + y.toNat < 128 by omega,
                show ¬ x.toNat * 256 + y.toNat < 256 by omega,
                show x.toNat * 256 + y.toNat < 65536 by omega, ite_false, ite_true, hb',
                List.cons_append, List.nil_append, List.cons.injEq, true_and]
              exact ⟨eq_ofNat (by omega), eq_ofNat (by omega), trivial⟩
            · simp only [ne_eq, Decidable.not_not] at hx0
              simp [hx0] at h
          | [], h => simp at h
          | [_], h => simp at h
        · simp only [h2, ite_false] at h
          by_cases h3 : b.toNat = 0x83
          · simp only [h3, ite_true] at h
            match tl, h with
            | x :: y :: z :: r, h =>
              have hx := x.toNat_lt
              have hy := y.toNat_lt
              have hz := z.toNat_lt
              by_cases hx0 : x.toNat ≠ 0
              · simp only [hx0, ite_true, Option.some.injEq, Prod.mk.injEq, ne_eq,
                  not_false_eq_true] at h
                obtain ⟨rfl, rfl⟩ := h
                refine ⟨by simp [maxLen]; omega, ?_⟩
                have hb' : b = 0x83 := UInt8.toNat_inj.mp (by simp [h3])
                simp only [encodeLen,
                  show ¬ x.toNat * 65536 + y.toNat * 256 + z.toNat < 128 by omega,
                  show ¬ x.toNat * 65536 + y.toNat * 256 + z.toNat < 256 by omega,
                  show ¬ x.toNat * 65536 + y.toNat * 256 + z.toNat < 65536 by omega,
                  show x.toNat * 65536 + y.toNat * 256 + z.toNat < 16777216 by omega,
                  ite_false, ite_true, hb', List.cons_append, List.nil_append,
                  List.cons.injEq, true_and]
                exact ⟨eq_ofNat (by omega), eq_ofNat (by omega), eq_ofNat (by omega), trivial⟩
              · simp only [ne_eq, Decidable.not_not] at hx0
                simp [hx0] at h
            | [], h => simp at h
            | [_], h => simp at h
            | [_, _], h => simp at h
          · simp only [h3, ite_false] at h
            by_cases h4 : b.toNat = 0x84
            · simp only [h4, ite_true] at h
              match tl, h with
              | x :: y :: z :: w :: r, h =>
                have hx := x.toNat_lt
                have hy := y.toNat_lt
                have hz := z.toNat_lt
                have hw := w.toNat_lt
                by_cases hx0 : x.toNat ≠ 0
                · simp only [hx0, ite_true, Option.some.injEq, Prod.mk.injEq, ne_eq,
                    not_false_eq_true] at h
                  obtain ⟨rfl, rfl⟩ := h
                  refine ⟨by simp [maxLen]; omega, ?_⟩
                  have hb' : b = 0x84 := UInt8.toNat_inj.mp (by simp [h4])
                  simp only [encodeLen,
                    show ¬ x.toNat * 16777216 + y.toNat * 65536 + z.toNat * 256 + w.toNat < 128
                      by omega,
                    show ¬ x.toNat * 16777216 + y.toNat * 65536 + z.toNat * 256 + w.toNat < 256
                      by omega,
                    show ¬ x.toNat * 16777216 + y.toNat * 65536 + z.toNat * 256 + w.toNat < 65536
                      by omega,
                    show ¬ x.toNat * 16777216 + y.toNat * 65536 + z.toNat * 256 + w.toNat
                      < 16777216 by omega,
                    ite_false, hb', List.cons_append, List.nil_append,
                    List.cons.injEq, true_and]
                  exact ⟨eq_ofNat (by omega), eq_ofNat (by omega), eq_ofNat (by omega),
                    eq_ofNat (by omega), trivial⟩
                · simp only [ne_eq, Decidable.not_not] at hx0
                  simp [hx0] at h
              | [], h => simp at h
              | [_], h => simp at h
              | [_, _], h => simp at h
              | [_, _, _], h => simp at h
            · simp [h4] at h

theorem decodeLen_encode (n : Nat) (rest : List UInt8) (hn : n < maxLen) :
    decodeLen (encodeLen n ++ rest) = some (n, rest) := by
  unfold maxLen at hn
  have e0 : (UInt8.ofNat n).toNat = n % 256 := toNat_ofNat n
  have e1 : (UInt8.ofNat (n / 256)).toNat = n / 256 % 256 := toNat_ofNat _
  have e2 : (UInt8.ofNat (n / 65536)).toNat = n / 65536 % 256 := toNat_ofNat _
  have e3 : (UInt8.ofNat (n / 16777216)).toNat = n / 16777216 % 256 := toNat_ofNat _
  unfold encodeLen
  by_cases h0 : n < 128
  · simp only [h0, ite_true, List.singleton_append, decodeLen, e0,
      show n % 256 = n by omega]
  · by_cases h1 : n < 256
    · simp only [h0, h1, ite_true, ite_false, List.cons_append, List.nil_append, decodeLen, e0]
      simp only [show n % 256 = n by omega]
      simp [h0]
    · by_cases h2 : n < 65536
      · simp only [h0, h1, h2, ite_true, ite_false, List.cons_append, List.nil_append,
          decodeLen, e0, e1]
        simp
        omega
      · by_cases h3 : n < 16777216
        · simp only [h0, h1, h2, h3, ite_true, ite_false, List.cons_append, List.nil_append,
            decodeLen, e0, e1, e2]
          simp
          omega
        · simp only [h0, h1, h2, h3, ite_false, List.cons_append, List.nil_append,
            decodeLen, e0, e1, e2, e3]
          simp
          omega

/-! ### Element: soundness, round trip, non-malleability -/

/-- A successful parse returns a valid value, and the input is exactly its
encoding followed by the rest. Nothing is invented and nothing is skipped. -/
theorem parse_sound {inp rest : List UInt8} {v : Tlv}
    (h : parse inp = some (v, rest)) : Valid v ∧ inp = encode v ++ rest := by
  match inp with
  | [] => simp [parse] at h
  | t :: tl =>
    unfold parse at h
    by_cases ht : tagOk t = true
    · simp only [ht, ite_true] at h
      split at h
      · rename_i n r hd
        obtain ⟨hn, hr⟩ := decodeLen_sound hd
        by_cases hle : n ≤ r.length
        · simp only [hle, ite_true, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hlen : (List.take n r).length = n := by simp; omega
          refine ⟨⟨ht, by rw [hlen]; exact hn⟩, ?_⟩
          simp only [encode, hlen, hr, List.cons_append, List.append_assoc,
            List.take_append_drop]
        · simp [hle] at h
      · simp at h
    · simp [ht] at h

/-- Round trip: parsing the encoding of a valid value, followed by anything,
returns that value and exactly the trailing bytes. -/
theorem parse_encode (v : Tlv) (rest : List UInt8) (hv : Valid v) :
    parse (encode v ++ rest) = some (v, rest) := by
  obtain ⟨ht, hn⟩ := hv
  simp only [encode, List.cons_append, parse, ht, ite_true, List.append_assoc,
    decodeLen_encode _ _ hn, List.length_append, Nat.le_add_right, List.take_left',
    List.drop_left']

/-- Different values have different encodings. -/
theorem encode_injective {v w : Tlv} (h : encode v = encode w) (hv : Valid v) (hw : Valid w) :
    v = w := by
  have h1 := parse_encode v [] hv
  have h2 := parse_encode w [] hw
  rw [h] at h1
  rw [h1] at h2
  simp only [Option.some.injEq, Prod.mk.injEq] at h2
  exact h2.1

/-- Non-malleability: if two byte strings both parse completely to the same
value, they are the same byte string. An attacker cannot produce a second,
different encoding of a signature or certificate field that this parser
accepts. -/
theorem non_malleable {a b : List UInt8} {v : Tlv}
    (ha : parse a = some (v, [])) (hb : parse b = some (v, [])) : a = b := by
  rw [(parse_sound ha).2, (parse_sound hb).2]

/-- The parser never claims more bytes than it was given:
input length = header + contents + rest. -/
theorem parse_consumed {inp rest : List UInt8} {v : Tlv}
    (h : parse inp = some (v, rest)) :
    inp.length = 1 + (encodeLen v.contents.length).length + v.contents.length + rest.length := by
  rw [(parse_sound h).2]
  simp only [encode, List.length_cons, List.length_append]
  omega

/-! ### Rejections the specification requires -/

theorem rejects_indefinite (t : UInt8) (rest : List UInt8) : parse (t :: 0x80 :: rest) = none := by
  simp only [parse]
  split <;> simp_all [decodeLen]

theorem rejects_long_form_for_short (t x : UInt8) (rest : List UInt8) (hx : x.toNat < 128) :
    parse (t :: 0x81 :: x :: rest) = none := by
  simp only [parse]
  split
  · simp only [decodeLen]
    simp [Nat.not_le.mpr hx]
  · rfl

theorem rejects_leading_zero (t y : UInt8) (rest : List UInt8) :
    parse (t :: 0x82 :: 0x00 :: y :: rest) = none := by
  simp only [parse]
  split <;> simp_all [decodeLen]

theorem rejects_high_tag (rest : List UInt8) (t : UInt8) (ht : t.toNat % 32 = 31) :
    parse (t :: rest) = none := by
  simp [parse, tagOk, ht]

theorem rejects_short_contents (t : UInt8) (rest : List UInt8) (n : Nat) (r : List UInt8)
    (hd : decodeLen rest = some (n, r)) (hshort : r.length < n) :
    parse (t :: rest) = none := by
  simp only [parse, hd]
  split
  · rw [ite_eq_right (by omega)]
  · rfl

end ParserBench.Der
