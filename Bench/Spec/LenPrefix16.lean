import Bench.Spec.Common

/-! # Task: 16-bit length-prefixed field

Wire format: two bytes giving the body length (big-endian), then the body.
Used, for example, by TLS for many variable-length vectors. -/

namespace Bench.LenPrefix16

/-- The value carried: the body bytes. -/
abbrev T := List UInt8

/-- Bodies that fit a 16-bit length. -/
def Valid (b : T) : Prop := b.length < 65536

/-- The only valid encoding of a body. -/
def encode (b : T) : List UInt8 := Bench.be 2 b.length ++ b

def render (b : T) : String := Bench.hex b

end Bench.LenPrefix16
