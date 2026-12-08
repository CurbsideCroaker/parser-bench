import Bench.Spec.Base64Line

/-! # Task: strict Base64 line, at production speed

The format is exactly that of the `Base64Line` task (RFC 4648 canonical
Base64 followed by a line feed), and so is `encode`. The difference is the
interface and the budget: the parser reads a `ByteArray`, returns the decoded
bytes as a `ByteArray` together with the number of input bytes consumed, and
must decode inputs of tens of megabytes within the time limit. A parser that
first converts the whole input to a `List` is too slow and too large. -/

namespace Bench.Base64Fast

abbrev T := ByteArray

def Valid (_ : T) : Prop := True

def encode (v : T) : List UInt8 := Bench.Base64Line.encode v.toList

/-- Size and a polynomial checksum, so that large outputs print briefly. -/
def render (v : T) : String :=
  s!"{v.size}:{v.foldl (fun acc b => (acc * 131 + b.toNat) % 1000000007) 0}"

end Bench.Base64Fast
