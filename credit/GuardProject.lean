import GuardGrid
import Reclaim

/-! Physical output may discard a complete file with no current version.
The virtual path only covers the currently positive IDs. -/

namespace Ticket.LSM.Guarded
open Machine Machine.Raw Path.Sparse Discard

def Positive (k : Schema) (xs : List IDs) (p : Nat → Nat → Nat) :=
  ∀ i, i < xs.length → ∀ y ∈ arrived xs i, Fresh k (arrived xs i) y → 0 < p i y

theorem retained_head {k : Schema} {xs : List IDs} {i : Nat} {r : List Slot}
    (ord : Ordered k xs) (inside : i < xs.length) (st : Stored k xs (i+1) r)
    (all : ∀ y ∈ arrived xs i, Fresh k (arrived xs i) y → ∃ f ∈ virtual r, y ∈ f)
    {x : Nat} (here : x ∈ arrived xs i) :
    ∃ g ∈ display r, x ∈ g := by
  obtain ⟨y,hy,ly,key⟩ := newest k here
  obtain ⟨f,hf,yf⟩ := all y hy ly
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hf
  obtain ⟨s,hs,h,sh,eq,fg⟩ := st a ha
  have le : s ≤ i := Nat.le_of_lt_succ hs
  have small : s < xs.length := Nat.lt_of_le_of_lt le inside
  have yh := eq.1 y yf
  have byBirth := (in_universe small).mp (sh yh)
  have thenX : x ∈ arrived xs s := by
    apply (in_universe small).mpr
    apply Nat.le_trans _ byBirth
    apply Nat.le_of_not_gt
    intro before
    have newer := ord.later y (arrived_sub xs i hy) x (arrived_sub xs i here) key.symm before
    exact Nat.not_lt_of_ge (ly x here key) newer
  have gx : x ∈ a.surface := by
    rw [fg]
    exact frozen_iff.mpr ⟨thenX,y,yh,earlier (grow le) ly,key⟩
  have ne : a.surface ≠ [] := by intro emp; rw [emp] at gx; contradiction
  obtain ⟨g,hg,same⟩ := clean_seen (List.mem_map.mpr ⟨a,ha,rfl⟩ :
    a.surface ∈ r.map Slot.surface) ne
  exact ⟨g,hg,same.1 x gx⟩


theorem subset {xs : List IDs} {p : Path.Input} {i : Nat}
    {c : Path.Frame} (born : p.born = birth xs)
    (inside : i < xs.length) (good : Required p i c) :
    ∀ f ∈ c, f ⊆ arrived xs i := by
  intro f hf x hx
  rw [in_universe inside,← born]
  exact (good.2.1 f hf).2 x hx

theorem recovers {k : Schema} {xs : List IDs} {p : Nat → Nat → Nat} {i : Nat}
    {r : List Slot} {c : Path.Frame}
    (ord : Ordered k xs) (unique : valid xs) (fall : Falling xs p)
    (pos : Positive k xs p) (inside : i < xs.length)
    (good : Required (dynamic xs (down k xs p) (dropping k fall)) i c)
    (st : Stored k xs (i+1) r) (virt : virtual r = c) :
    Path.OriginalAt (dynamic xs (down k xs p) (dropping k fall)) i (display r) := by
  refine ⟨clean_unique _,fun _ h => (visible unique st h).1,?_⟩
  intro x
  rw [show (dynamic xs (down k xs p) (dropping k fall)).born = birth xs by rfl,
    ← in_universe inside]
  constructor
  · intro here
    apply retained_head ord inside st _ here
    intro y hy fy
    rw [virt]
    apply good.2.2 y ((in_universe inside).mp hy)
    simpa only [dynamic,down,charge,if_pos fy] using pos i inside y hy fy
  · rintro ⟨f,hf,xf⟩
    exact (visible unique st hf).2 xf

theorem ledger {k : Schema} {xs : List IDs} {p : Nat → Nat → Nat}
    {i : Nat} {r : List Slot} {cs : List Path.Frame} {v : IDs}
    (ord : Ordered k xs) (unique : valid xs) (fall : Falling xs p)
    (pos : Positive k xs p)
    (stop : i+cs.length ≤ xs.length) (st : Stored k xs i r)
    (sub : ∀ g ∈ display r, g ⊆ v) (inc : v ⊆ arrived xs i)
    (good : ValidFrom (dynamic xs (down k xs p) (dropping k fall)) i cs) :
    let a := dynamic xs (down k xs p) (dropping k fall)
    let fs := scan k xs i (projectFrom k xs i r cs)
    fs.length = cs.length ∧ Path.OriginalFrom a i fs ∧
    LSM.buildFrom k p i (prune k v (display r)) fs ≤ Path.buildFrom a i (virtual r) cs ∧
    Path.reads fs ≤ Path.reads cs := by
  induction cs generalizing i r v with
  | nil => exact ⟨rfl,trivial,Nat.le_refl _,Nat.le_refl _⟩
  | cons c cs ih =>
    rw [List.length_cons] at stop
    have inside : i < xs.length := by omega
    obtain ⟨head,tail⟩ := good
    have now := subset rfl inside head
    have next := store st now
    have same := shadow_eq k (arrived xs i) r c
    have fr := recovers ord unique fall pos inside head next same
    have keep := keeps_cover ord rfl inside next fr
    obtain ⟨len,ok,write,read⟩ := ih (v:=arrived xs i) (by omega) next
      (fun _ h => (visible unique next h).2) (grow (Nat.le_succ i)) tail
    rw [same] at write
    dsimp only [projectFrom,scan,List.length_cons,Path.OriginalFrom,LSM.buildFrom,Path.buildFrom]
    rw [births sub now inc]
    refine ⟨congrArg Nat.succ len,⟨keep,ok⟩,Nat.add_le_add (display_build p ord unique now) write,?_⟩
    have small := display_size (evolve k (arrived xs i) r c)
    simp only [evolve,List.length_map] at small
    exact Nat.add_le_add (Nat.le_trans (List.length_filter_le _ _) small) read

def output (k : Schema) (xs : List IDs) (cs : List Path.Frame) :=
  collect k xs (project k xs cs)

theorem projected {k : Schema} {xs : List IDs} {p : Nat → Nat → Nat}
    (ord : Ordered k xs) (unique : valid xs) (fall : Falling xs p)
    (pos : Positive k xs p)
    {cs : List Path.Frame}
    (good : Accepted (dynamic xs (down k xs p) (dropping k fall)) cs) :
    let fs := output k xs cs
    Raw.Covers xs fs ∧
    LSM.buildFrom k p 0 [] fs ≤ Path.build (dynamic xs (down k xs p) (dropping k fall)) cs ∧
    Path.reads fs ≤ Path.reads cs := by
  have stop : 0+cs.length ≤ xs.length := Nat.le_of_eq ((Nat.zero_add _).trans good.1.symm)
  have empty : Stored k xs 0 [] := by intro a h; contradiction
  obtain ⟨len,ok,write,read⟩ := ledger (v:=[]) ord unique fall pos stop empty
    (by intro g h; simp [display,clean] at h) (List.nil_subset _) good.2
  exact ⟨(dynamic_original (fall:=dropping k fall)).mp
    ⟨good.1.trans len.symm,ok⟩,write,read⟩

#print axioms recovers
#print axioms ledger
#print axioms projected
end Ticket.LSM.Guarded
