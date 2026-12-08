import Bench.Spec.DerTree

/-! # Task: a whole DER tree, at production speed

The format and its rules are exactly those of the `DerTree` task. The
difference is the interface and the budget: the parser reads a `ByteArray`,
primitive contents are returned as `ByteArray`s, and the parser must handle
inputs of tens of megabytes (large primitive values, and nesting a thousand
levels deep) within the time limit. -/

namespace Bench.DerTreeFast

inductive Node where
  | prim (tag : UInt8) (contents : ByteArray)
  | cons (tag : UInt8) (children : List Node)

abbrev T := Node

/- The same tree with list contents, as in the `DerTree` task. -/
mutual
def toTree : Node → Bench.DerTree.Node
  | .prim t c => .prim t c.toList
  | .cons t cs => .cons t (toTreeList cs)

def toTreeList : List Node → List Bench.DerTree.Node
  | [] => []
  | n :: ns => toTree n :: toTreeList ns
end

def encode (v : T) : List UInt8 := Bench.DerTree.encode (toTree v)

def Valid (v : T) : Prop := Bench.DerTree.ValidNode (toTree v)

def digest (c : ByteArray) : Nat := c.foldl (fun acc b => (acc * 131 + b.toNat) % 1000000007) 0

mutual
def render : Node → String
  | .prim t c => s!"p{t.toNat}:{c.size}:{digest c}"
  | .cons t cs => s!"c{t.toNat}(" ++ renderList cs ++ ")"

def renderList : List Node → String
  | [] => ""
  | [n] => render n
  | n :: ns => render n ++ "," ++ renderList ns
end

end Bench.DerTreeFast
