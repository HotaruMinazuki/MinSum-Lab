import DescriptorProbe

/-! One L trace per line, same key:quote format as PrecisionRunner.
Each reply step has six fields: width, live descriptors, jobs, input
blocks, written blocks and a ledger. The synthetic fee on creation
is one plus the step modulo five plus the sum of (version+2) over
current heads. Masks are for testing only. -/
namespace Ticket.DescriptorIO
open Machine LSM LSM.Descriptor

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

def entry (item : IDs × Nat) : String := mask item.1 ++ ":" ++ toString item.2

def traceLine (line : String) : IO String := do
  unless line.startsWith "L " do throw (IO.userError "expected L followed by a trace")
  let mut cursor := begin
  let mut old : Array Nat := #[]
  let mut ledger : Ledger := []
  let mut replies := #[]
  let mut i := 0
  for row in (line.drop 2).splitOn ";" do
    let pairs ← (tokens row).mapM pair
    let keys := (pairs.map Prod.fst).toArray
    let values := (pairs.map Prod.snd).toArray
    if keys.extract 0 old.size != old then throw (IO.userError "prior keys changed")
    let k : Schema := ⟨fun x => keys[x]!,id⟩
    let fresh := List.range' old.size (keys.size-old.size)
    let (next,a) := step k cursor i fresh (fun x => values[x]!)
    let charge : Retirement.Tariff := fun t H =>
      1 + t%5 + ((heads k next.heap.live.seen H).map (·+2)).sum
    let paid := written charge i a
    let read := scanned ledger a
    ledger := post charge i ledger a
    replies := replies.push (String.intercalate "|" [toString next.heap.cache.width,
      String.intercalate "," (a.current.map current),String.intercalate "," (a.tasks.map job),
      toString read,toString paid,String.intercalate "," (ledger.map entry)])
    cursor := next
    old := keys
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

end Ticket.DescriptorIO

def main : IO Unit := Ticket.DescriptorIO.interact
