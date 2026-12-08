import Bench.Spec.Common

/-! # Task: HTTP/1.1 chunked transfer coding, canonical form

RFC 9112 section 7.1. The body is a sequence of chunks, each written as its
size in hexadecimal, CRLF, the chunk data, CRLF; it ends with the last chunk
`0` CRLF and a final CRLF. This task fixes one canonical form: lowercase hex
without leading zeros, no chunk extensions, no trailer fields, every data
chunk nonempty and shorter than 2^32 bytes.

Disagreement between two parsers about where a chunked body ends is the root
of HTTP request smuggling. -/

namespace Bench.Chunked

abbrev T := List (List UInt8)

/-- Lowercase hexadecimal digit for 0..15. -/
def hexDigit (d : Nat) : UInt8 :=
  if d < 10 then UInt8.ofNat (48 + d) else UInt8.ofNat (87 + d)

/-- Lowercase hexadecimal without leading zeros. -/
def hexNum (n : Nat) : List UInt8 :=
  if _h : n < 16 then [hexDigit n]
  else hexNum (n / 16) ++ [hexDigit (n % 16)]
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

def crlf : List UInt8 := [13, 10]

def encodeChunks : List (List UInt8) → List UInt8
  | [] => []
  | c :: cs => hexNum c.length ++ crlf ++ c ++ crlf ++ encodeChunks cs

/-- The chunks, then the last chunk `0` CRLF, then the empty trailer CRLF. -/
def encode (cs : T) : List UInt8 := encodeChunks cs ++ [48] ++ crlf ++ crlf

def Valid (cs : T) : Prop := ∀ c ∈ cs, 0 < c.length ∧ c.length < 2 ^ 32

def render (cs : T) : String := "[" ++ String.intercalate "|" (cs.map Bench.hex) ++ "]"

end Bench.Chunked
