import Machine

/-! Text interface to the exact same execute as in Theorem.lean.
A line beginning @ resets the controller and gives the grid width q.
Each other line gives all current numerators ordered by version ID.
An empty row is written as a single period. -/
open Ticket.Machine

def natural (s : String) : IO Nat := do
  match s.toNat? with
  | some n => pure n
  | none => throw (IO.userError "expected a natural number")

def render (bs : List Bank) : String :=
  let masks := (cover bs).map (fun f => f.foldl (fun z x => z + 2^x) (0 : Nat))
  String.intercalate " " (masks.map toString)

def main : IO Unit := do
  let input ← IO.getStdin
  let mut t := 0
  let mut bs : List Bank := []
  let mut versions := 0
  let mut q := 0
  repeat
    let row ← input.getLine
    if row.isEmpty then break
    let line := row.trim
    if line.startsWith "@" then
      q ← natural (line.drop 1)
      if q == 0 then throw (IO.userError "positive grid width required")
      t := 0
      bs := []
      versions := 0
    else
      if q == 0 then throw (IO.userError "missing @q")
      let parts := if line == "." then [] else line.splitOn " "
      let a := (← parts.mapM natural).toArray
      if a.size < versions then throw (IO.userError "missing version")
      let fresh := List.range' versions (a.size-versions)
      for i in [:q] do
        bs := execute t (fun x => a[x]!) (if i==0 then fresh else []) bs
        t := t+1
      versions := a.size
      IO.println (render bs)
