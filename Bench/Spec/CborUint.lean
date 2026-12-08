import Bench.Spec.Common

/-! # Task: CBOR unsigned integer, preferred serialization

RFC 8949 major type 0. The initial byte is `0x00`-`0x17` for 0..23, or
`0x18`/`0x19`/`0x1a`/`0x1b` followed by a 1/2/4/8-byte big-endian argument.
Deterministic encoding (RFC 8949 section 4.2) requires the shortest form, so
`18 05` (5 in the one-byte form) is rejected. CBOR is used by WebAuthn and COSE. -/

namespace Bench.CborUint

abbrev T := Nat

def Valid (n : T) : Prop := n < 2 ^ 64

def encode (n : T) : List UInt8 :=
  if n < 24 then [UInt8.ofNat n]
  else if n < 2 ^ 8 then 0x18 :: Bench.be 1 n
  else if n < 2 ^ 16 then 0x19 :: Bench.be 2 n
  else if n < 2 ^ 32 then 0x1a :: Bench.be 4 n
  else 0x1b :: Bench.be 8 n

def render (n : T) : String := toString n

end Bench.CborUint
