import Freeze

/-!
Cost of an LSM path, with actual set differences. Virtual paths and
physical paths may both contain overlaps and may rearrange on empty steps.
-/
namespace Ticket.LSM
open Machine Machine.Raw

def buildFrom (k : Schema) (p : Nat → Nat → Nat) (i : Nat) (prev : Path.Frame) :
    List Path.Frame → Nat
  | [] => 0
  | c::cs => total (localPrice k (p i)) (Path.New prev c) + buildFrom k p (i+1) c cs

def score (k : Schema) (p : Nat → Nat → Nat) (q : Nat) (cs : List Path.Frame) :=
  buildFrom k p 0 [] cs + Path.reads cs*q

def projectFrom (k : Schema) (xs : List IDs) (i : Nat) (r : List Slot) :
    List Path.Frame → List Path.Frame
  | [] => []
  | c::cs =>
    let r' := evolve k (arrived xs i) r c
    display r' :: projectFrom k xs (i+1) r' cs

def project (k : Schema) (xs : List IDs) := projectFrom k xs 0 []

theorem display_build {k : Schema} {xs : List IDs} {i : Nat}
    {r : List Slot} {now : Path.Frame} (p : Nat → Nat → Nat)
    (ord : Ordered k xs) (unique : valid xs)
    (sub : ∀ f ∈ now, f ⊆ arrived xs i) :
    total (localPrice k (p i)) (Path.New (display r)
      (display (evolve k (arrived xs i) r now))) ≤
    total (total (down k xs p i)) (Path.New (virtual r) now) := by
  let realFiles := display (evolve k (arrived xs i) r now)
  let changed := Path.New (virtual r) now
  have uq : Path.Unique realFiles := clean_unique _
  have nd : realFiles.Nodup := List.Pairwise.imp
    (S := fun a b => a ≠ b) (fun {a b} h eq => h (by subst b; exact Path.Same.refl a)) uq
  calc
    _ ≤ total (localPrice k (p i)) (changed.map (frozen k (arrived xs i))) := by
      apply support (List.Pairwise.filter _ nd)
      exact fun _ h _ => ⟨display_new h,Nat.le_refl _⟩
    _ = total (fun f => localPrice k (p i) (frozen k (arrived xs i) f)) changed := by
      simp only [total,List.map_map,Function.comp_def]
    _ ≤ _ := by
      apply total_mono
      intro f hf
      exact frozen_le ord unique (sub f (Path.mem_new.mp hf).1)

theorem subset_frame {xs : List IDs} {p : Path.Input} {i : Nat}
    {c : Path.Frame} (born : p.born = birth xs)
    (inside : i < xs.length) (good : Path.OriginalAt p i c) :
    ∀ f ∈ c, f ⊆ arrived xs i := by
  intro f hf x hx
  rw [in_universe inside,← born]
  exact (good.2.2 x).mpr ⟨f,hf,hx⟩

theorem display_frame {k : Schema} {xs : List IDs} {p : Path.Input} {i : Nat}
    {r : List Slot} {c : Path.Frame}
    (ord : Ordered k xs) (unique : valid xs) (born : p.born = birth xs)
    (inside : i < xs.length) (good : Path.OriginalAt p i c)
    (st : Stored k xs (i+1) r) (virt : virtual r = c) :
    Path.OriginalAt p i (display r) := by
  refine ⟨clean_unique _,fun _ h => (visible unique st h).1,?_⟩
  intro x
  rw [born,← in_universe inside]
  constructor
  · intro here
    apply retained ord inside st _ here
    intro y hy
    rw [virt]
    apply (good.2.2 y).mp
    rw [born]
    exact (in_universe inside).mp hy
  · rintro ⟨f,hf,xf⟩
    exact (visible unique st hf).2 xf

theorem physical_le_from {k : Schema} {xs : List IDs} {p : Nat → Nat → Nat}
    (ord : Ordered k xs) (unique : valid xs) (fall : Falling xs p)
    {i : Nat} {r : List Slot} {cs : List Path.Frame}
    (stop : i+cs.length ≤ xs.length) (st : Stored k xs i r)
    (good : Path.OriginalFrom (dynamic xs (down k xs p) (dropping k fall)) i cs) :
    let a := dynamic xs (down k xs p) (dropping k fall)
    let fs := projectFrom k xs i r cs
    fs.length = cs.length ∧ Path.OriginalFrom a i fs ∧
    buildFrom k p i (display r) fs ≤ Path.buildFrom a i (virtual r) cs ∧
    Path.reads fs ≤ Path.reads cs := by
  induction cs generalizing i r with
  | nil => exact ⟨rfl,trivial,Nat.le_refl _,Nat.le_refl _⟩
  | cons c cs ih =>
    rw [List.length_cons] at stop
    have inside : i < xs.length := by omega
    obtain ⟨head,tail⟩ := good
    have sub := subset_frame rfl inside head
    have next := store st sub
    have same := shadow_eq k (arrived xs i) r c
    have fr := display_frame ord unique rfl inside head next same
    obtain ⟨len,ok,write,read⟩ := ih (by omega) next tail
    rw [same] at write
    dsimp only [projectFrom,List.length_cons,Path.OriginalFrom,buildFrom,Path.buildFrom]
    refine ⟨congrArg Nat.succ len,⟨fr,ok⟩,Nat.add_le_add (display_build p ord unique sub) write,?_⟩
    have small := display_size (evolve k (arrived xs i) r c)
    simp only [evolve,List.length_map] at small
    exact Nat.add_le_add small read

theorem virtual_le_from {k : Schema} {xs : List IDs} {p : Nat → Nat → Nat}
    (fall : Falling xs p) {i : Nat} (prev : Path.Frame) {cs : List Path.Frame}
    (stop : i+cs.length ≤ xs.length)
    (good : Path.OriginalFrom (dynamic xs (down k xs p) (dropping k fall)) i cs) :
    Path.buildFrom (dynamic xs (down k xs p) (dropping k fall)) i prev cs ≤
      buildFrom k p i prev cs := by
  induction cs generalizing i prev with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    rw [List.length_cons] at stop
    have inside : i < xs.length := by omega
    obtain ⟨head,tail⟩ := good
    have sub := subset_frame rfl inside head
    rw [Path.buildFrom,buildFrom]
    apply Nat.add_le_add _ (ih c (by omega) tail)
    apply total_mono
    intro f hf
    exact down_le k (p:=p) (sub f (Path.mem_new.mp hf).1)

theorem projection {k : Schema} {xs : List IDs} {p : Nat → Nat → Nat}
    (ord : Ordered k xs) (unique : valid xs) (fall : Falling xs p)
    {cs : List Path.Frame} (good : Raw.Covers xs cs) :
    Raw.Covers xs (project k xs cs) ∧
    buildFrom k p 0 [] (project k xs cs) ≤
      Path.build (dynamic xs (down k xs p) (dropping k fall)) cs ∧
    Path.reads (project k xs cs) ≤ Path.reads cs := by
  have thePath := (dynamic_original (fall:=dropping k fall)).mpr good
  have stop : 0+cs.length ≤ xs.length := by simp only [Nat.zero_add,good.1,Nat.le_refl]
  have empty : Stored k xs 0 [] := by intro a h; contradiction
  obtain ⟨len,ok,write,read⟩ := physical_le_from ord unique fall stop empty thePath.2
  exact ⟨(dynamic_original (fall:=dropping k fall)).mp
    ⟨thePath.1.trans len.symm,ok⟩,write,read⟩

theorem comparison {k : Schema} {xs : List IDs} {p : Nat → Nat → Nat}
    (fall : Falling xs p) {cs : List Path.Frame} (good : Raw.Covers xs cs) :
    Path.build (dynamic xs (down k xs p) (dropping k fall)) cs ≤ buildFrom k p 0 [] cs := by
  have thePath := (dynamic_original (fall:=dropping k fall)).mpr good
  have stop : 0+cs.length ≤ xs.length := by simp only [Nat.zero_add,good.1,Nat.le_refl]
  exact virtual_le_from fall [] stop thePath.2

#print axioms Ticket.LSM.projection
#print axioms Ticket.LSM.comparison

end Ticket.LSM
