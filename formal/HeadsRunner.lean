import TrimCausal

/-! Live directory and job driver. Each row lists key:(quote+1), using zero if stale, for all
arrived IDs in order. The key callback receives only the fresh IDs.
An attempt to ask for any stale price makes the check fail. -/
namespace Ticket.HeadsIO
open Machine LSM LSM.Descriptor Threshold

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

def mask (f : IDs) : String :=
  toString (f.foldl (fun z x => z + 2^x) (0 : Nat))

def current (p : Descriptor.File × Option Descriptor.File) : String :=
  mask p.1.members ++ ":" ++ toString p.1.stored ++ ":" ++
    match p.2 with | none => "0" | some d => mask d.members

def job (j : Job) : String :=
  mask j.target ++ ":" ++ (if j.batch then "1" else "0") ++ ":" ++
    String.intercalate "+" (j.read.map (fun d => mask d.members))

def traceLine (line : String) : IO String := do
  let mut cursor := Heads.begin
  let mut replies := #[]
  let mut i := 0
  for row in line.splitOn ";" do
    let pairs ← (tokens row).mapM pair
    let n := cursor.count
    if pairs.length < n then throw (IO.userError "short row")
    let keys := ((pairs.drop n).map Prod.fst).toArray
    let k : Schema := ⟨fun x => if x < n then panic! "past key" else keys[x-n]!,id⟩
    let fresh := List.range' n keys.size
    let values := (pairs.map Prod.snd).toArray
    let (a,s) := Heads.step k i cursor fresh fun x =>
      if values[x]! == 0 then panic! "stale price" else values[x]!-1
    replies := replies.push (String.intercalate "|" [toString s.cache.width,
      toString s.dir.size,toString s.cache.prices.size,
      String.intercalate "," (a.current.map current),String.intercalate "," (a.tasks.map job)])
    cursor := s
    i := i+1
  return String.intercalate ";" replies.toList

def interact : IO Unit := do
  let inp ← IO.getStdin
  let out ← IO.getStdout
  repeat
    let raw ← inp.getLine
    if raw.isEmpty then break
    if !raw.trim.isEmpty then out.putStrLn (← traceLine raw.trim)
  out.flush

end Ticket.HeadsIO

def main : IO Unit := Ticket.HeadsIO.interact
