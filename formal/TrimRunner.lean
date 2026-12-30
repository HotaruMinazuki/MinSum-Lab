import TrimDevice

/-! Each input line starts with F (additive) or L (projected LSM)
and a pipe. Every step lists all IDs so far, as key:quote, ordered by
arrival and then by stamp within a batch. A period means no IDs yet.
Only the new batch and the current row are passed to the device. -/
open Ticket Ticket.Machine Ticket.Machine.Raw Ticket.Threshold.Pieces

def parsePair (s : String) : IO (Nat × Nat) := do
  match s.splitOn ":" with
  | [k,w] =>
    match k.toNat?, w.toNat? with
    | some a,some b => return (a,b)
    | _,_ => throw (IO.userError "expected two naturals")
  | _ => throw (IO.userError "expected key:quote")

def encode (c : Path.Frame) : String :=
  String.intercalate "," (c.map fun f => toString (f.foldl (fun z x => z + 2^x) (0 : Nat)))

def evaluateLine (line : String) : IO String := do
  let [mode,body] := line.splitOn "|" | throw (IO.userError "expected mode|rows")
  unless mode == "F" || mode == "L" do throw (IO.userError "bad mode")
  let mut c := start
  let mut frames := #[]
  let mut keys : Array Nat := #[]
  for step in body.splitOn ";" do
    let row ← (if step == "." then [] else step.splitOn " ").mapM parsePair
    let count := keys.size
    let next := (row.map Prod.fst).toArray
    unless next.extract 0 count == keys do throw (IO.userError "prefix changed")
    keys := next
    let b := List.range' count (keys.size-count)
    let schema : LSM.Schema := ⟨fun x => keys[x]?.getD 0,id⟩
    let prices := (row.map Prod.snd).toArray
    let now := issue (if mode == "L" then some schema else none) frames.size c b
      (fun x => prices[x]?.getD 0)
    c := now.2
    frames := frames.push (encode now.1)
  return String.intercalate ";" frames.toList

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    IO.println (← evaluateLine line.trim)
