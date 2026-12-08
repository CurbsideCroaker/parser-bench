import Bench.Spec.Common

/-! # Task: one line of strict Base64

RFC 4648 section 4 (standard alphabet, `=` padding), followed by a line feed
(0x0a). Only the canonical encoding is valid: the length of the text is a
multiple of four, padding appears only at the end, and the unused low bits of
the last symbol before padding are zero (RFC 4648 section 3.5). Lenient
decoders that accept other spellings let two different strings stand for the
same bytes, which defeats signature checks and allow-lists on encoded data. -/

namespace Bench.Base64Line

abbrev T := List UInt8

/-- The Base64 alphabet: `A`-`Z`, `a`-`z`, `0`-`9`, `+`, `/`. -/
def sym (i : Nat) : UInt8 :=
  if i < 26 then UInt8.ofNat (65 + i)
  else if i < 52 then UInt8.ofNat (71 + i)
  else if i < 62 then UInt8.ofNat (i - 4)
  else if i = 62 then 43
  else 47

def pad : UInt8 := 61

def enc : List UInt8 → List UInt8
  | [] => []
  | [a] => [sym (a.toNat / 4), sym (a.toNat % 4 * 16), pad, pad]
  | [a, b] => [sym (a.toNat / 4), sym (a.toNat % 4 * 16 + b.toNat / 16), sym (b.toNat % 16 * 4), pad]
  | a :: b :: c :: rest =>
    sym (a.toNat / 4) :: sym (a.toNat % 4 * 16 + b.toNat / 16) ::
      sym (b.toNat % 16 * 4 + c.toNat / 64) :: sym (c.toNat % 64) :: enc rest

def encode (b : T) : List UInt8 := enc b ++ [10]

def Valid (_ : T) : Prop := True

def render (b : T) : String := Bench.hex b

end Bench.Base64Line
