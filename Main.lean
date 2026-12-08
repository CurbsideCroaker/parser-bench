import ParserBench.Der

open ParserBench.Der

/-! Command-line oracle: reads one hex string per line from stdin and prints,
for each line, `accept <tag> <contents-length> <rest-length>` or `reject`.
Used for differential testing against other DER implementations. -/

def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def parseHex : List Char → Option (List UInt8)
  | [] => some []
  | a :: b :: cs => do
    let x ← hexVal a
    let y ← hexVal b
    let r ← parseHex cs
    pure (UInt8.ofNat (x * 16 + y) :: r)
  | [_] => none

def toHex (bs : List UInt8) : String :=
  let d := "0123456789abcdef".toList
  String.join (bs.map fun b => String.ofList [d[b.toNat / 16]!, d[b.toNat % 16]!])

def handle (line : String) : String :=
  match parseHex (line.toList.filter fun c => !c.isWhitespace) with
  | none => "badhex"
  | some bs =>
    match parse bs with
    | some (v, rest) => s!"accept {v.tag.toNat} {v.contents.length} {rest.length} {toHex v.contents}"
    | none => "reject"

partial def loop (h : IO.FS.Stream) (o : IO.FS.Stream) : IO Unit := do
  let line ← h.getLine
  if line.isEmpty then return
  o.putStrLn (handle line)
  o.flush
  loop h o

def main : IO Unit := do
  loop (← IO.getStdin) (← IO.getStdout)
