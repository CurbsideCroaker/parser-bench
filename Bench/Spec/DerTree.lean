import Bench.Spec.Common

/-! # Task: a whole ASN.1 DER tree

X.690 DER with one-byte identifiers. An identifier with bit 6 (0x20) clear is
primitive: its contents are raw bytes. With bit 6 set it is constructed: its
contents are a sequence of complete DER elements, parsed recursively, which
must fill the contents exactly. Lengths follow the DER rules of the `DerTlv`
task (short form below 128, otherwise the shortest long form, at most four
length bytes). This is the shape of X.509 certificates and of every
SEQUENCE/SET in PKIX. -/

namespace Bench.DerTree

inductive Node where
  | prim (tag : UInt8) (contents : List UInt8)
  | cons (tag : UInt8) (children : List Node)
deriving Repr

abbrev T := Node

def encodeLen (n : Nat) : List UInt8 :=
  if n < 128 then [UInt8.ofNat n]
  else if n < 2 ^ 8 then 0x81 :: Bench.be 1 n
  else if n < 2 ^ 16 then 0x82 :: Bench.be 2 n
  else if n < 2 ^ 24 then 0x83 :: Bench.be 3 n
  else 0x84 :: Bench.be 4 n

mutual
def encode : Node → List UInt8
  | .prim t c => t :: (encodeLen c.length ++ c)
  | .cons t cs => t :: (encodeLen (encodeList cs).length ++ encodeList cs)

def encodeList : List Node → List UInt8
  | [] => []
  | n :: ns => encode n ++ encodeList ns
end

mutual
/-- Primitive nodes carry a primitive identifier, constructed nodes a
constructed one; no high-tag-number form; every length below 2^32. -/
def ValidNode : Node → Prop
  | .prim t c => t.toNat % 32 ≠ 31 ∧ t.toNat / 32 % 2 = 0 ∧ c.length < 2 ^ 32
  | .cons t cs => t.toNat % 32 ≠ 31 ∧ t.toNat / 32 % 2 = 1 ∧
      (encodeList cs).length < 2 ^ 32 ∧ ValidList cs

def ValidList : List Node → Prop
  | [] => True
  | n :: ns => ValidNode n ∧ ValidList ns
end

def Valid (v : T) : Prop := ValidNode v

mutual
def render : Node → String
  | .prim t c => s!"p{t.toNat}:{Bench.hex c}"
  | .cons t cs => s!"c{t.toNat}(" ++ renderList cs ++ ")"

def renderList : List Node → String
  | [] => ""
  | [n] => render n
  | n :: ns => render n ++ "," ++ renderList ns
end

end Bench.DerTree
