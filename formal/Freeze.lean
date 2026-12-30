import Versions

/-!
A pair follows one continuous lifetime of a virtual file. Its physical
image is fixed at first appearance, even if more recent versions arrive.
Reordering the members of a set does not count as a new file.
-/
namespace Ticket.LSM
open Machine Machine.Raw

structure Slot where
  shadow : IDs
  surface : IDs
deriving Repr

def prior (r : List Slot) (f : IDs) := r.find? fun a => decide (Path.Same f a.shadow)

def attach (k : Schema) (u : IDs) (r : List Slot) (f : IDs) : Slot :=
  ⟨f, match prior r f with
      | none => frozen k u f
      | some a => a.surface⟩

def evolve (k : Schema) (u : IDs) (r : List Slot) (now : Path.Frame) :=
  now.map (attach k u r)

def virtual (r : List Slot) := r.map Slot.shadow

/-- Remove empty images and coalesce all equal sets. -/
def clean : Path.Frame → Path.Frame
  | [] => []
  | f::fs => if f = [] ∨ Path.Seen f (clean fs) then clean fs else f :: clean fs

def display (r : List Slot) := clean (r.map Slot.surface)

theorem clean_sub (c : Path.Frame) : clean c ⊆ c := by
  induction c with
  | nil => exact fun _ h => h
  | cons f fs ih =>
    rw [clean]
    split
    · exact fun _ h => List.mem_cons_of_mem f (ih h)
    · intro x hx
      exact List.mem_cons.mpr ((List.mem_cons.mp hx).imp_right (@ih x))

theorem clean_nonempty {c : Path.Frame} {f : IDs} (hf : f ∈ clean c) : f ≠ [] := by
  induction c with
  | nil => contradiction
  | cons g gs ih =>
    rw [clean] at hf
    split at hf
    · exact ih hf
    · rename_i no
      rcases List.mem_cons.mp hf with rfl|h
      · exact fun e => no (.inl e)
      · exact ih h

theorem clean_seen {c : Path.Frame} {f : IDs} (hf : f ∈ c) (ne : f ≠ []) :
    Path.Seen f (clean c) := by
  induction c with
  | nil => contradiction
  | cons g gs ih =>
    rw [clean]
    rcases List.mem_cons.mp hf with rfl|h
    · split
      · rename_i ok
        exact ok.resolve_left ne
      · exact ⟨_,List.mem_cons_self,Path.Same.refl _⟩
    · obtain ⟨a,ha,eq⟩ := ih h
      split
      · exact ⟨a,ha,eq⟩
      · exact ⟨a,List.mem_cons_of_mem _ ha,eq⟩

theorem clean_unique (c : Path.Frame) : Path.Unique (clean c) := by
  induction c with
  | nil => exact .nil
  | cons g gs ih =>
    rw [clean]
    split
    · exact ih
    · rename_i no
      exact List.pairwise_cons.mpr ⟨fun h hh eq => no (.inr ⟨h,hh,eq⟩),ih⟩

theorem clean_length (c : Path.Frame) : (clean c).length ≤ c.length := by
  induction c with
  | nil => exact Nat.le_refl _
  | cons g gs ih =>
    rw [clean,List.length_cons]
    split
    · exact Nat.le_succ_of_le ih
    · exact Nat.succ_le_succ ih

theorem display_size (r : List Slot) : (display r).length ≤ r.length := by
  simpa only [List.length_map] using clean_length (r.map Slot.surface)

theorem shadow_eq (k : Schema) (u : IDs) (r : List Slot) (now : Path.Frame) :
    virtual (evolve k u r now) = now := by
  simp [virtual,evolve,List.map_map,Function.comp_def,attach]

theorem prior_none {r : List Slot} {f : IDs} (none : prior r f = .none) :
    ¬Path.Seen f (virtual r) := by
  rintro ⟨g,hg,eq⟩
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
  exact List.find?_eq_none.mp none a ha (decide_eq_true eq)

theorem prior_some {r : List Slot} {f : IDs} {a : Slot} (hit : prior r f = some a) :
    a ∈ r ∧ Path.Same f a.shadow :=
  ⟨List.mem_of_find?_eq_some hit,of_decide_eq_true (List.find?_some (p := fun b : Slot => decide (Path.Same f b.shadow)) hit)⟩

/-- An old image remains represented whenever a virtual set is reused.
Thus every genuinely new physical file has a newly created preimage. -/
theorem display_new {k : Schema} {u : IDs} {r : List Slot} {now : Path.Frame} :
    Path.New (display r) (display (evolve k u r now)) ⊆
        (Path.New (virtual r) now).map (frozen k u) := by
  intro g hg
  obtain ⟨cg,notseen⟩ := Path.mem_new.mp hg
  have ne := clean_nonempty cg
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (clean_sub _ cg)
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp ha
  cases h : prior r f with
  | none =>
    refine List.mem_map.mpr ⟨f,Path.mem_new.mpr ⟨hf,prior_none h⟩,?_⟩
    simp [attach,h]
  | some b =>
    apply False.elim
    apply notseen
    apply clean_seen _ ne
    exact List.mem_map.mpr ⟨b,(prior_some h).1,by simp [attach,h]⟩

/-- Each pair in the state immediately before step i has a creation step
strictly earlier than i. The witness h is the original ordering. -/
def Stored (k : Schema) (xs : List IDs) (i : Nat) (r : List Slot) :=
  ∀ a ∈ r, ∃ s < i, ∃ h : IDs, h ⊆ arrived xs s ∧ Path.Same a.shadow h ∧
    a.surface = frozen k (arrived xs s) h

theorem store {k : Schema} {xs : List IDs} {i : Nat}
    {r : List Slot} {now : Path.Frame}
    (old : Stored k xs i r) (sub : ∀ f ∈ now, f ⊆ arrived xs i) :
    Stored k xs (i+1) (evolve k (arrived xs i) r now) := by
  intro a ha
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp ha
  cases h : prior r f with
  | none =>
    exact ⟨i,Nat.lt_succ_self _,f,sub f hf,Path.Same.refl _,by simp [attach,h]⟩
  | some b =>
    obtain ⟨hb,eq⟩ := prior_some h
    obtain ⟨s,hs,g,sg,eg,fg⟩ := old b hb
    exact ⟨s,Nat.lt_succ_of_lt hs,g,sg,eq.trans eg,by simp [attach,h,fg]⟩

theorem visible {k : Schema} {xs : List IDs} {i : Nat} {r : List Slot}
    (unique : valid xs) (st : Stored k xs (i+1) r) {g : IDs} (hg : g ∈ display r) :
    g.Nodup ∧ g ⊆ arrived xs i := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (clean_sub _ hg)
  obtain ⟨s,hs,h,_,_,eq⟩ := st a ha
  rw [eq]
  exact ⟨List.Pairwise.filter _ (arrived_nd unique s),
    fun _ hx => grow (Nat.le_of_lt_succ hs) (frozen_iff.mp hx).1⟩

theorem retained {k : Schema} {xs : List IDs} {i : Nat} {r : List Slot}
    (ord : Ordered k xs) (inside : i < xs.length) (st : Stored k xs (i+1) r)
    (all : ∀ y ∈ arrived xs i, ∃ f ∈ virtual r, y ∈ f)
    {x : Nat} (here : x ∈ arrived xs i) :
    ∃ g ∈ display r, x ∈ g := by
  obtain ⟨y,hy,ly,key⟩ := newest k here
  obtain ⟨f,hf,yf⟩ := all y hy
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

end Ticket.LSM
