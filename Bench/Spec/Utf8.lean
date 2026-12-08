import Bench.Spec.Common

/-! # Task: one UTF-8 code point

RFC 3629. Only shortest-form encodings of Unicode scalar values are valid:
overlong forms (such as `c0 af` for '/'), UTF-16 surrogates (U+D800..U+DFFF),
values above U+10FFFF, and malformed continuation bytes are rejected.
Overlong forms have been used to slip `../` past path filters. -/

namespace Bench.Utf8

abbrev T := Nat

/-- Unicode scalar values. -/
def Valid (c : T) : Prop := c < 0x110000 ∧ (c < 0xD800 ∨ 0xDFFF < c)

def encode (c : T) : List UInt8 :=
  if c < 0x80 then [UInt8.ofNat c]
  else if c < 0x800 then
    [UInt8.ofNat (0xC0 + c / 64), UInt8.ofNat (0x80 + c % 64)]
  else if c < 0x10000 then
    [UInt8.ofNat (0xE0 + c / 4096), UInt8.ofNat (0x80 + c / 64 % 64),
      UInt8.ofNat (0x80 + c % 64)]
  else
    [UInt8.ofNat (0xF0 + c / 262144), UInt8.ofNat (0x80 + c / 4096 % 64),
      UInt8.ofNat (0x80 + c / 64 % 64), UInt8.ofNat (0x80 + c % 64)]

def render (c : T) : String := toString c

end Bench.Utf8
