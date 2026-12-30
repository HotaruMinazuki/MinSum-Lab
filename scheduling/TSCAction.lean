import TSCPlan

namespace Ticket.Threshold.Runs
open Machine

def Answer.plus (ms : Book) (z : Answer) : Answer := ⟨z.pools,ms++z.marks⟩

def initialFile (w : Nat → Nat) (t : Nat) (xs : IDs) : File :=
  ⟨xs,fresh w t t xs,t+total w xs⟩

def incoming (w : Nat → Nat) (t : Nat) (xs : IDs) (ps : List Bucket) :=
  if xs=[] then (⟨ps,[]⟩ : Answer)
  else
    let f := initialFile w t xs
    Answer.plus f.jobs (arrange t f [] ps)

def updatedFile (t : Nat) (p : Bucket) : File :=
  ⟨p.root.ids,refill t p.cap p.root.jobs,p.cap+completed t p.root.jobs⟩

def activate (t : Nat) (p : Bucket) (ps : List Bucket) :=
  Answer.plus (emit t p.cap p.root.jobs) (arrange t (updatedFile t p) p.rest ps)

def fire (t : Nat) (ps : List Bucket) :=
  match rankBuckets ps with
  | [] => (⟨ps,[]⟩ : Answer)
  | p::tail => if p.wake=t then activate t p tail else ⟨ps,[]⟩

def cycle (w : Nat → Nat) (t : Nat) (xs : IDs) (ps : List Bucket) :=
  let u := incoming w t xs ps
  Answer.plus u.marks (fire t u.pools)

theorem plus_map (xs : Book) (z : Answer) :
    addMarks (raw xs) z.unpack = (Answer.plus xs z).unpack := by
  simp [addMarks,Answer.plus,Answer.unpack]

theorem initial_map (w : Nat → Nat) (t : Nat) (xs : IDs) :
    bornBox w t xs=(initialFile w t xs).unpack := by
  simp [bornBox,freshTags,initialFile,File.unpack,fresh_raw,schedule_length]

theorem incoming_map (w : Nat → Nat) (t : Nat) (xs : IDs) (ps : List Bucket) :
    accept w t xs (ps.map Bucket.unpack)=(incoming w t xs ps).unpack := by
  unfold accept incoming
  split
  · rfl
  · have eq : ∀ f : File, replan t f.unpack [] (ps.map Bucket.unpack)=
          (arrange t f [] ps).unpack := fun f => arrange_map _ f [] _
    simp only [initial_map,log,eq,plus_map]

theorem updated_map (t : Nat) (p : Bucket) :
    nextBox t p.unpack=(updatedFile t p).unpack := by
  simp [nextBox,updatedFile,File.unpack]

theorem activate_map (t : Nat) (p : Bucket) (ps : List Bucket) :
    dispatch t p.unpack (ps.map Bucket.unpack)=(activate t p ps).unpack := by
  simp only [dispatch,activate,ceiling,root,rest,log,updated_map,arrange_map,← emit_eq,plus_map]

theorem fire_map (t : Nat) (ps : List Bucket) :
    wake t (ps.map Bucket.unpack)=(fire t ps).unpack := by
  simp only [wake,fire,order_map]
  cases rankBuckets ps with
  | nil => rfl
  | cons p ps =>
    simp only [List.map_cons,clock,activate_map]
    split <;> rfl

theorem cycle_map (w : Nat → Nat) (t : Nat) (xs : IDs) (ps : List Bucket) :
    execute w t xs (ps.map Bucket.unpack)=(cycle w t xs ps).unpack := by
  have out : ∀ z : Answer, z.unpack.pools=z.pools.map Bucket.unpack := fun _ => rfl
  have marks : ∀ z : Answer, z.unpack.marks=raw z.marks := fun _ => rfl
  simp only [execute,cycle,combine,incoming_map,marks,out,fire_map,plus_map]

#print axioms incoming_map
#print axioms fire_map
#print axioms cycle_map
end Ticket.Threshold.Runs
