import TSCSpan

namespace Ticket.Threshold.Runs
open Machine

structure File where
  ids : IDs
  jobs : Book
  due : Nat
deriving Repr, DecidableEq

structure Bucket where
  root : File
  rest : List File
  wake : Nat
  bonus : Nat
deriving Repr, DecidableEq

structure Index where
  pools : List Bucket
  pending : IDs
deriving Repr, DecidableEq

structure Answer where
  pools : List Bucket
  marks : Book
deriving Repr, DecidableEq

def File.unpack (f : File) : Box := ⟨f.ids,raw f.jobs,f.due⟩
def Bucket.unpack (p : Bucket) : Pool := ⟨p.root.unpack,p.rest.map File.unpack,p.wake,p.bonus⟩
def Answer.unpack (z : Answer) : Out := ⟨z.pools.map Bucket.unpack,raw z.marks⟩
def Index.unpack (s : Index) : Store := ⟨s.pools.map Bucket.unpack,s.pending⟩

def Bucket.files (p : Bucket) := p.root::p.rest
def Bucket.cap (p : Bucket) := p.root.due
def all (ps : List Bucket) := ps.flatMap Bucket.files
def keys (xs : List File) := xs.flatMap File.ids
def schedule (xs : List File) := xs.flatMap File.jobs
def balance (t : Nat) (xs : List File) := total (fun f => f.due-t) xs
def reserve (t : Nat) (ps : List Bucket) := balance t (all ps)+total Bucket.bonus ps

def Index.frame (s : Index) :=
  let fs := (all s.pools).map File.ids
  if s.pending=[] then fs else s.pending::fs

def File.grow (k : Nat) (f : File) : File :=
  ⟨f.ids,f.jobs.map (Span.grow k),f.due*k⟩
def Bucket.grow (k : Nat) (p : Bucket) : Bucket :=
  ⟨p.root.grow k,p.rest.map (File.grow k),p.wake*k,p.bonus*k⟩
def Index.grow (k : Nat) (s : Index) : Index :=
  ⟨s.pools.map (Bucket.grow k),s.pending⟩

@[simp] theorem stamp (f : File) : f.unpack.due=f.due := rfl
@[simp] theorem content (f : File) : f.unpack.ids=f.ids := rfl
@[simp] theorem log (f : File) : f.unpack.jobs=raw f.jobs := rfl
@[simp] theorem clock (p : Bucket) : p.unpack.wake=p.wake := rfl
@[simp] theorem ceiling (p : Bucket) : p.unpack.cap=p.cap := rfl
@[simp] theorem root (p : Bucket) : p.unpack.root=p.root.unpack := rfl
@[simp] theorem rest (p : Bucket) : p.unpack.rest=p.rest.map File.unpack := rfl

@[simp] theorem all_map (ps : List Bucket) :
    fs (ps.map Bucket.unpack)=(all ps).map File.unpack := by
  simp [all,fs,List.flatMap_map,List.map_flatMap,Bucket.files,Pool.files]

@[simp] theorem keys_map (xs : List File) : ids (xs.map File.unpack)=keys xs := by
  simp [ids,keys,List.flatMap_map]

@[simp] theorem schedule_map (xs : List File) :
    jobs (xs.map File.unpack)=raw (schedule xs) := by
  induction xs with
  | nil => rfl
  | cons f xs ih =>
    rw [List.map_cons,jobs_cons,ih,log]
    exact (raw_append _ _).symm

@[simp] theorem balance_map (t : Nat) (xs : List File) :
    rent t (xs.map File.unpack)=balance t xs := by
  simp [balance,rent,total,List.map_map,Function.comp_def]

@[simp] theorem reserve_map (t : Nat) (ps : List Bucket) :
    phi t (ps.map Bucket.unpack)=reserve t ps := by
  rw [phi,all_map,balance_map,reserve]
  simp [extras,total,List.map_map,Function.comp_def,Bucket.unpack]

@[simp] theorem frame_map (s : Index) : s.unpack.frame=s.frame := by
  simp only [Store.frame,Store.parts,Index.unpack,all_map,Index.frame]
  split <;> simp [output,List.map_map,Function.comp_def]

@[simp] theorem grow_file (k : Nat) (f : File) :
    (f.grow k).unpack=Dilate.box k f.unpack := by
  simp only [File.grow,File.unpack,grow_raw]
  rfl

@[simp] theorem grow_bucket (k : Nat) (p : Bucket) :
    (p.grow k).unpack=Dilate.pool k p.unpack := by
  simp [Bucket.grow,Bucket.unpack,List.map_map,Function.comp_def,Dilate.pool]

@[simp] theorem grow_index (k : Nat) (s : Index) :
    (s.grow k).unpack=Dilate.store k s.unpack := by
  simp [Index.grow,Index.unpack,List.map_map,Function.comp_def,Dilate.store]

def rankFiles (xs : List File) := xs.mergeSort fun a b => decide (a.due≤b.due)
def rankBuckets (ps : List Bucket) := ps.mergeSort fun p q =>
  decide (p.wake<q.wake ∨ p.wake=q.wake ∧ q.cap≤p.cap)

def included (e : Nat) (ps : List Bucket) := ps.filter fun p => decide (p.cap≤e)
def outside (e : Nat) (ps : List Bucket) := ps.filter fun p => !decide (p.cap≤e)

@[simp] theorem rank_map (xs : List File) :
    rank (xs.map File.unpack)=(rankFiles xs).map File.unpack :=
  by symm; apply List.map_mergeSort; intros; rfl

@[simp] theorem order_map (ps : List Bucket) :
    order (ps.map Bucket.unpack)=(rankBuckets ps).map Bucket.unpack :=
  by symm; apply List.map_mergeSort; intros; rfl

@[simp] theorem included_map (e : Nat) (ps : List Bucket) :
    captured e (ps.map Bucket.unpack)=(included e ps).map Bucket.unpack := by
  simp [captured,included,List.filter_map,Function.comp_def]

@[simp] theorem outside_map (e : Nat) (ps : List Bucket) :
    free e (ps.map Bucket.unpack)=(outside e ps).map Bucket.unpack := by
  simp [free,outside,List.filter_map,Function.comp_def]

#print axioms frame_map
#print axioms grow_index
#print axioms order_map
end Ticket.Threshold.Runs
