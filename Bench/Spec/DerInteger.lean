import Bench.Spec.Common

/-! # Task: ASN.1 DER INTEGER

Tag `02`, a short-form length, then the value in big-endian two's complement
using the fewest bytes: no leading `00` before a byte below `80`, no leading
`ff` before a byte at or above `80`, and at least one byte. Accepting the
non-minimal forms is what made ECDSA signatures malleable (Bitcoin BIP 66).
This task covers integers whose contents fit 126 bytes. -/

namespace Bench.DerInteger

abbrev T := Int

/-- Minimal big-endian two's complement bytes of `i`. -/
def twos (i : Int) : List UInt8 :=
  if -128 ≤ i ∧ i < 128 then [UInt8.ofNat (i % 256).toNat]
  else twos (i / 256) ++ [UInt8.ofNat (i % 256).toNat]
termination_by i.natAbs
decreasing_by omega

/-- Integers whose minimal encoding has at most 126 bytes. -/
def Valid (i : T) : Prop := -(2 ^ 1007) ≤ i ∧ i < 2 ^ 1007

def encode (i : T) : List UInt8 := 0x02 :: UInt8.ofNat (twos i).length :: twos i

def render (i : T) : String := toString i

end Bench.DerInteger
