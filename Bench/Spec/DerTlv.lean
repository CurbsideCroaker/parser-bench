import Bench.Spec.Common

/-! # Task: one ASN.1 DER tag-length-value element

X.690 DER, restricted to one-byte identifiers (low-tag-number form) and
lengths below 2^32. The length uses the short form for 0..127 and otherwise
the long form with the fewest bytes; the indefinite form is not DER.
DER is the encoding of X.509 certificates and of ECDSA signatures. -/

namespace Bench.DerTlv

structure Tlv where
  tag : UInt8
  contents : List UInt8
deriving Repr, DecidableEq

abbrev T := Tlv

def encodeLen (n : Nat) : List UInt8 :=
  if n < 128 then [UInt8.ofNat n]
  else if n < 2 ^ 8 then 0x81 :: Bench.be 1 n
  else if n < 2 ^ 16 then 0x82 :: Bench.be 2 n
  else if n < 2 ^ 24 then 0x83 :: Bench.be 3 n
  else 0x84 :: Bench.be 4 n

/-- One-byte identifiers (tag number field is not 31) and lengths below 2^32. -/
def Valid (v : T) : Prop := v.tag.toNat % 32 ≠ 31 ∧ v.contents.length < 2 ^ 32

def encode (v : T) : List UInt8 := v.tag :: (encodeLen v.contents.length ++ v.contents)

def render (v : T) : String := s!"{v.tag.toNat}:{Bench.hex v.contents}"

end Bench.DerTlv
