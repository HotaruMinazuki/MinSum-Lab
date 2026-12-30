import DescriptorLaw

/-!
A physical comparator need only store the current version of each key,
including markers. It can drop superseded versions immediately. Expand
each file, once and for all, by the older versions of the keys it holds.
The expansion neither anticipates future versions nor creates a charge
on an unchanged logical set, even if its row order changes.
-/
namespace Ticket.LSM.Resident
open Machine Machine.Raw

def At (k : Schema) (xs : List IDs) (i : Nat) (C : Path.Frame) :=
  (∀ f ∈ C, f.Nodup ∧ f ⊆ arrived xs i) ∧
  (∀ x ∈ arrived xs i, Fresh k (arrived xs i) x → ∃ f ∈ C, x ∈ f)

def Holds (k : Schema) (xs : List IDs) (cs : List Path.Frame) :=
  xs.length = cs.length ∧ ∀ i, ∀ h : i < cs.length, At k xs i cs[i]

def older (k : Schema) (xs : List IDs) (f : IDs) :=
  xs.flatten.filter fun x =>
    decide (∃ y ∈ f, k.key x = k.key y ∧ k.stamp x ≤ k.stamp y)

def lift (k : Schema) (xs : List IDs) (c : Path.Frame) :=
  clean (c.map (older k xs))

variable {k : Schema} {xs : List IDs} {f g : IDs} {x i : Nat} {A C : Path.Frame}

theorem mem_older : x ∈ older k xs f ↔
    x ∈ xs.flatten ∧ ∃ y ∈ f, k.key x = k.key y ∧ k.stamp x ≤ k.stamp y := by
  simp only [older,List.mem_filter,decide_eq_true_eq]

theorem ordered_sub (ord : Ordered k xs) (hi : i < xs.length) (sub : f ⊆ arrived xs i) :
    older k xs f ⊆ arrived xs i := by
  intro x hx
  obtain ⟨whereX,y,hy,key,stamp⟩ := mem_older.mp hx
  rw [in_universe hi]
  apply Nat.le_trans _ ((in_universe hi).mp (sub hy))
  apply Nat.le_of_not_gt
  intro newer
  exact Nat.not_lt_of_ge stamp (ord.later y (arrived_sub xs i (sub hy)) x whereX key.symm newer)

theorem contains (sub : f ⊆ arrived xs i) : f ⊆ older k xs f := by
  intro x hx
  exact mem_older.mpr ⟨arrived_sub xs i (sub hx),x,hx,rfl,Nat.le_refl _⟩

theorem same_heads (ord : Ordered k xs) (u : valid xs) (sub : f ⊆ arrived xs i)
    (nd : f.Nodup) :
    (Descriptor.heads k (arrived xs i) (older k xs f)).Perm
      (Descriptor.heads k (arrived xs i) f) := by
  apply Descriptor.perm_of_same (List.Pairwise.filter _ (List.Pairwise.filter _ u))
    (List.Pairwise.filter _ nd)
  constructor
  · intro x hx
    obtain ⟨here,live⟩ := Descriptor.mem_heads.mp hx
    obtain ⟨inside,y,hy,key,le⟩ := mem_older.mp here
    have eq := ord.unique x inside y (arrived_sub xs i (sub hy)) key
      (Nat.le_antisymm le (live y (sub hy) key.symm))
    exact Descriptor.mem_heads.mpr ⟨eq.symm ▸ hy,live⟩
  · intro x hx
    obtain ⟨here,live⟩ := Descriptor.mem_heads.mp hx
    exact Descriptor.mem_heads.mpr ⟨contains sub here,live⟩

theorem same_older (k : Schema) (xs : List IDs) (eq : Path.Same f g) :
    older k xs f = older k xs g := by
  apply List.filter_congr
  intro x _
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨y,hy,key,stamp⟩
    exact ⟨y,eq.1 y hy,key,stamp⟩
  · rintro ⟨y,hy,key,stamp⟩
    exact ⟨y,eq.2 y hy,key,stamp⟩

theorem new_sub (k : Schema) (xs : List IDs) (A C : Path.Frame) :
    Path.New (lift k xs A) (lift k xs C) ⊆ (Path.New A C).map (older k xs) := by
  intro g hg
  obtain ⟨hit,absent⟩ := Path.mem_new.mp hg
  have ne := clean_nonempty hit
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp (clean_sub _ hit)
  refine List.mem_map.mpr ⟨f,Path.mem_new.mpr ⟨hf,?_⟩,rfl⟩
  rintro ⟨a,ha,eq⟩
  exact absent (clean_seen (List.mem_map.mpr ⟨a,ha,(same_older k xs eq).symm⟩) ne)

theorem new_nodup (k : Schema) (xs : List IDs) (A C : Path.Frame) :
    (Path.New (lift k xs A) (lift k xs C)).Nodup := by
  have unique : Path.Unique (lift k xs C) := clean_unique _
  have nd : (lift k xs C).Nodup := List.Pairwise.imp
    (S := fun a b => a ≠ b) (fun {a b} h eq => h (by subst b; exact Path.Same.refl a)) unique
  exact List.Pairwise.filter _ nd

theorem covers (ord : Ordered k xs) (u : valid xs) {cs : List Path.Frame}
    (path : Holds k xs cs) : Raw.Covers xs (cs.map (lift k xs)) := by
  refine ⟨by rw [List.length_map,path.1],?_⟩
  intro i hi
  have ht : i < cs.length := by simpa using hi
  have inside : i < xs.length := by rwa [path.1]
  obtain ⟨sub,all⟩ := path.2 i ht
  rw [List.getElem_map]
  refine ⟨clean_unique _,?_,?_⟩
  · intro g hg
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp (clean_sub _ hg)
    exact List.Pairwise.filter _ u
  · intro x
    constructor
    · intro hx
      obtain ⟨y,hy,live,key⟩ := newest k hx
      obtain ⟨f,hf,here⟩ := all y hy live
      have yes : x ∈ older k xs f :=
        mem_older.mpr ⟨arrived_sub xs i hx,y,here,key,live x hx key⟩
      have ne : older k xs f ≠ [] := fun eq => by rw [eq] at yes; contradiction
      obtain ⟨g,hg,same⟩ := clean_seen (List.mem_map_of_mem (f:=older k xs) hf) ne
      exact ⟨g,hg,same.1 x yes⟩
    · rintro ⟨g,hg,xg⟩
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp (clean_sub _ hg)
      exact ordered_sub ord inside (sub f hf).2 xg

theorem shorter (k : Schema) (xs : List IDs) (cs : List Path.Frame) :
    Path.reads (cs.map (lift k xs)) ≤ Path.reads cs := by
  induction cs with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    have len : (lift k xs c).length ≤ c.length := by
      simpa only [List.length_map] using clean_length (c.map (older k xs))
    exact Nat.add_le_add len ih

#print axioms ordered_sub
#print axioms same_heads
#print axioms new_sub
#print axioms covers
#print axioms shorter
end Ticket.LSM.Resident
