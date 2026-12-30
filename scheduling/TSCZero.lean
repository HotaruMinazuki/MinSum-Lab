import TSCEq

namespace Ticket.Threshold.Runs
open Machine

def tagFile (f : File) (zs : IDs) (b : File) :=
  if b.compare f then {b with ids:=zs++b.ids} else b

def tagPool (f : File) (zs : IDs) (p : Bucket) : Bucket :=
  {p with root:=tagFile f zs p.root,rest:=p.rest.map (tagFile f zs)}

def findHost (prev : Path.Frame) (t budget : Nat) (z : Answer) : Option File :=
  match (all z.pools).find? (fun f => !decide (Path.Seen f.ids prev)) with
  | some k => some k
  | none => (all z.pools).find? (fun f =>
      decide (mass f.jobs + reserve t z.pools ≤ budget + 3*mass z.marks))

def deliver (prev : Path.Frame) (t budget : Nat) (z : Answer) (zs : IDs) :=
  if zs=[] then z.pools else
    match findHost prev t budget z with
    | some f => z.pools.map (tagPool f zs)
    | none => z.pools

def close (s : Index) (t : Nat) (zs : IDs) (z : Answer) : Index :=
  if mass z.marks=0 then ⟨z.pools,zs⟩ else ⟨deliver s.frame t (reserve t s.pools) z zs,[]⟩

def tick (w : Nat → Nat) (t : Nat) (xs : IDs) (s : Index) :=
  close s t (deferred w xs s.pending) (cycle w t (entering w xs) s.pools)

theorem tag_map (x : File) (zs : IDs) (f : File) :
    label x.unpack zs f.unpack=(tagFile x zs f).unpack := by
  simp only [label,tagFile,File.compare_true]
  split <;> rfl

theorem tagPool_map (x : File) (zs : IDs) (p : Bucket) :
    amend x.unpack zs p.unpack=(tagPool x zs p).unpack := by
  simp [amend,tagPool,Bucket.unpack,Function.comp_def,tag_map]

theorem findHost_map (prev : Path.Frame) (t budget : Nat) (z : Answer) :
    host prev t budget z.unpack=(findHost prev t budget z).map File.unpack := by
  simp only [host,findHost,Answer.unpack,all_map,List.find?_map,Function.comp_def,content,
    log,raw_length,reserve_map]
  cases (all z.pools).find? (fun f => !decide (Path.Seen f.ids prev)) <;> rfl

theorem deliver_map (prev : Path.Frame) (t budget : Nat) (z : Answer) (zs : IDs) :
    affix prev t budget z.unpack zs=(deliver prev t budget z zs).map Bucket.unpack := by
  simp only [affix,deliver,findHost_map]
  split
  · rfl
  · cases findHost prev t budget z with
    | none => rfl
    | some f => simp [sealing,Answer.unpack,List.map_map,Function.comp_def,tagPool_map]

theorem close_map (s : Index) (t : Nat) (zs : IDs) (z : Answer) :
    (settle s.unpack t zs z.unpack).store=(close s t zs z).unpack := by
  have eq : z.unpack.marks=[] ↔ mass z.marks=0 := empty_raw _
  have bank : s.unpack.bank t=reserve t s.pools := reserve_map _ _
  simp only [settle,close,eq,frame_map,bank,deliver_map]
  split <;> rfl

theorem tick_map (w : Nat → Nat) (t : Nat) (xs : IDs) (s : Index) :
    (advance w t xs s.unpack).store=(tick w t xs s).unpack := by
  have pools : s.unpack.pools=s.pools.map Bucket.unpack := rfl
  have wait : s.unpack.pending=s.pending := rfl
  simp only [advance,tick,pools,wait,cycle_map,close_map]

#print axioms findHost_map
#print axioms tick_map
end Ticket.Threshold.Runs
