/-! Shared helpers for task specifications. Nothing here is for the solver to change. -/

namespace Bench

/-- Big-endian encoding of `n` in exactly `k` bytes (higher bits are dropped). -/
def be : Nat → Nat → List UInt8
  | 0, _ => []
  | k + 1, n => be k (n / 256) ++ [UInt8.ofNat (n % 256)]

def hexByte (b : UInt8) : String :=
  let d := "0123456789abcdef".toList
  String.ofList [d[b.toNat / 16]!, d[b.toNat % 16]!]

def hex (bs : List UInt8) : String := String.join (bs.map hexByte)

end Bench
