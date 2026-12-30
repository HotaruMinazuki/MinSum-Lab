import LSMStream

/-! One trace per line, semicolons separate steps. Each step is a list
of all current key:numerator:denominator triples in version order. The
key of an ID is fixed. Deletions and expiry markers have a price. -/
open Ticket Ticket.Machine Ticket.Machine.Raw Ticket.Machine.Raw.Fractional

def number (s : String) : IO Nat := do
  match s.toNat? with
  | some n => pure n
  | none => throw (IO.userError "expected an unsigned integer")

def token (s : String) : IO (Nat × Fee) := do
  match s.splitOn ":" with
  | [k,n,d] =>
    let z ← number d
    if h : 0 < z then return (← number k,⟨← number n,z,h⟩)
    else throw (IO.userError "zero denominator")
  | _ => throw (IO.userError "expected a key and a rational price")

def fmt (c : Path.Frame) : String :=
  let masks := c.map (fun f => f.foldl (fun z x => z + 2^x) (0 : Nat))
  String.intercalate "," (masks.map toString)

def query (line : String) : IO String := do
  let mut keys : Array Nat := #[]
  let mut rows : Array (Array Fee) := #[]
  let mut batches := #[]
  for row in line.splitOn ";" do
    let atStep ← (if row == "." then [] else row.splitOn " ").mapM token
    let nextKeys := (atStep.map Prod.fst).toArray
    if nextKeys.extract 0 keys.size != keys then throw (IO.userError "key mismatch")
    let fresh := List.range' keys.size (nextKeys.size-keys.size)
    batches := batches.push fresh
    keys := nextKeys
    rows := rows.push (atStep.map Prod.snd).toArray
  let xs := batches.toList
  let s : LSM.Schema := ⟨fun x => keys[x]!,id⟩
  let p : Tape := fun i x => rows[i]?.bind (·[x]?) |>.getD ⟨0,1,by decide⟩
  let q := resolution xs p
  let path := LSM.Stream.schedule s xs p
  let value := LSM.score s (numerator p q) q path
  return s!"{q} {value}|" ++ String.intercalate ";" (path.map fmt)

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    IO.println (← query line.trim)
