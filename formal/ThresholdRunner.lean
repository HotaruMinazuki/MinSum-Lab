import TSCDriver

/-!
One trace per line. Semicolons separate steps. Write a step with no
arrivals as a period. Tokens n/d are nonnegative weights of new IDs,
assigned in order starting at zero. Only the final diagnostic score
uses the common denominator of the full trace.
-/
open Ticket Ticket.Machine Ticket.Machine.Raw Ticket.Machine.Raw.Fractional
open Ticket.Threshold

def fraction (s : String) : IO Fee := do
  match s.splitOn "/" with
  | [n,d] =>
    match n.toNat?, d.toNat? with
    | some a, some b =>
      if h : 0 < b then return ⟨a,b,h⟩
      else throw (IO.userError "zero denominator")
    | _,_ => throw (IO.userError "expected natural numbers")
  | _ => throw (IO.userError "expected numerator/denominator")

def renderFrame (c : Path.Frame) : String :=
  String.intercalate "," (c.map fun f => toString (f.foldl (fun z x => z + 2^x) (0 : Nat)))

def solve (line : String) : IO String := do
  let mut current := Runs.begin
  let mut fees : Array Fee := #[]
  let mut frames := #[]
  let mut steps := #[]
  for step in line.splitOn ";" do
    let vals ← (if step == "." then [] else step.splitOn " ").mapM fraction
    let batch := List.range' fees.size vals.length
    fees := fees ++ vals.toArray
    let w : Cursor.Prices := fun x => fees[x]?.getD ⟨0,1,by decide⟩
    current := Runs.update frames.size current batch w
    frames := frames.push current.frame
    steps := steps.push batch
  let q := current.grid
  let w : Cursor.Prices := fun x => fees[x]?.getD ⟨0,1,by decide⟩
  let cost := Raw.score (fixed steps.toList (Cursor.units w q)) q frames.toList
  return s!"{q} {cost}|" ++ String.intercalate ";" (frames.toList.map renderFrame)

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    IO.println (← solve line.trim)
