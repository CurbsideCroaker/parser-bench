import Bench.Spec.Chunked

/-! # Task: HTTP/1.1 chunked body, at production speed

The format and its canonical rules are exactly those of the `Chunked` task.
The difference is the interface and the budget: the parser reads a
`ByteArray`, returns the chunks as `ByteArray`s, and must handle bodies of
tens of megabytes made of thousands of chunks within the time limit. -/

namespace Bench.ChunkedFast

abbrev T := List ByteArray

def encode (v : T) : List UInt8 := Bench.Chunked.encode (v.map ByteArray.toList)

def Valid (v : T) : Prop := Bench.Chunked.Valid (v.map ByteArray.toList)

def digest (c : ByteArray) : Nat := c.foldl (fun acc b => (acc * 131 + b.toNat) % 1000000007) 0

/-- Number of chunks, total size, and a checksum over all chunk sizes and contents. -/
def render (v : T) : String :=
  let d := v.foldl (fun acc c => (acc * 1000003 + c.size * 7 + digest c) % 1000000007) 0
  s!"{v.length}:{v.foldl (fun s c => s + c.size) 0}:{d}"

end Bench.ChunkedFast
