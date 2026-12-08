import Bench.Spec.Common

/-! # Task: unsigned LEB128, minimal form

Seven bits per byte, least significant group first; the high bit of a byte is
set when more bytes follow. Used by WebAssembly, DWARF and Protocol Buffers.
Only the shortest encoding is valid (so `80 00` for zero is rejected), and
values must be below 2^64. -/

namespace Bench.Leb128

abbrev T := Nat

def Valid (n : T) : Prop := n < 2 ^ 64

/-- The minimal LEB128 encoding. -/
def encode (n : Nat) : List UInt8 :=
  if _h : n < 128 then [UInt8.ofNat n]
  else UInt8.ofNat (n % 128 + 128) :: encode (n / 128)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

def render (n : T) : String := toString n

end Bench.Leb128
