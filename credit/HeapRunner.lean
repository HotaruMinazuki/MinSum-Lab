import HeapPrecision

/-! Batch mode, one independent trace per line.
  L .;8:100;8:200 8:13;8:5 8:26
  R 4:1;4:2 7:1
Use L for LSM and R for the unprojected algorithm. Every row holds all
current key:quote pairs in version-ID order, or "." if still empty.
The output is one line per trace with semicolon-separated d|masks steps.

Streaming mode starts with @L or @R. For each step, send "+ 8 9" with
only the new keys, or "+ ." for no arrivals. The request is ?d|count.
Then send "= 100 11" with every current quote, or "= ." if still empty.
The response is a single d|masks step. Quotes are unsigned integers. -/

open Ticket Ticket.Machine Ticket.Dyadic.Heaped

namespace Ticket.HeapIO

structure Session where
  projected : Bool
  time : Nat
  keys : Array Nat
  c : Cursor

def initialSession (projected : Bool) : Session := ⟨projected,0,#[],begin⟩

def parseNat (s : String) : IO Nat := do
  match s.toNat? with
  | some n => return n
  | none => throw (IO.userError "expected an unsigned integer")

def tokens (row : String) : List String :=
  if row.trim == "." then [] else (row.trim.splitOn " ").filter (fun s => !s.isEmpty)

def pair (s : String) : IO (Nat × Nat) := do
  match s.splitOn ":" with
  | [k,n] => return (← parseNat k,← parseNat n)
  | _ => throw (IO.userError "expected key:quote")

def masks (frame : Path.Frame) : String :=
  String.intercalate "," (frame.map
    (fun f => toString (f.foldl (fun z x => z + 2^x) (0 : Nat))))

def freshVersions (s : Session) (keys : Array Nat) : IDs :=
  List.range' s.keys.size (keys.size-s.keys.size)

def advance (s : Session) (keys values : Array Nat) : IO (Session × String) := do
  if keys.size != values.size then throw (IO.userError "missing or extra quote")
  if keys.extract 0 s.keys.size != s.keys then throw (IO.userError "prior keys changed")
  let fresh := freshVersions s keys
  let mode : Ticket.Dyadic.Cached.Mode := if s.projected then some ⟨fun x => keys[x]!,id⟩ else none
  let cache := materialize s.c s.time fresh (fun x => values[x]!)
  let next := decideStep mode s.c s.time fresh cache
  let output := toString cache.width ++ "|" ++ masks (display mode next)
  return (⟨s.projected,s.time+1,keys,next⟩,output)

def traceLine (line : String) : IO String := do
  unless line.startsWith "L " || line.startsWith "R " do
    throw (IO.userError "use L or R followed by a trace")
  let mut s := initialSession (line.startsWith "L ")
  let mut replies := #[]
  for row in (line.drop 2).splitOn ";" do
    let pairs ← (tokens row).mapM pair
    let (next,output) ← advance s (pairs.map Prod.fst).toArray (pairs.map Prod.snd).toArray
    s := next
    replies := replies.push output
  return String.intercalate ";" replies.toList

def interact : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  let mut s := initialSession false
  let mut pending : Option (Array Nat) := none
  repeat
    let raw ← input.getLine
    if raw.isEmpty then break
    let line := raw.trim
    if line.isEmpty then continue
    if line == "@L" || line == "@R" then
      s := initialSession (line == "@L")
      pending := none
    else if line.startsWith "+ " then
      if pending.isSome then throw (IO.userError "supply pending quotations first")
      let extra ← (tokens (line.drop 2)).mapM parseNat
      let keys := s.keys ++ extra.toArray
      let d := width s.c s.time (freshVersions s keys)
      pending := some keys
      output.putStrLn ("?" ++ toString d ++ "|" ++ toString keys.size)
      output.flush
    else if line.startsWith "= " then
      let some keys := pending | throw (IO.userError "missing arrival row")
      let values ← (tokens (line.drop 2)).mapM parseNat
      let (next,reply) ← advance s keys values.toArray
      s := next
      pending := none
      output.putStrLn reply
      output.flush
    else
      output.putStrLn (← traceLine line)
  if pending.isSome then throw (IO.userError "missing final quotations")

end Ticket.HeapIO

def main : IO Unit := Ticket.HeapIO.interact

