import LSMStream

/-! Whole-file garbage collection after frozen projection. Eligibility of
a version persists backwards until its birth. Eligible files were charged
the first time they appeared, even if the payload was zero. -/
namespace Ticket.LSM.Discard
open Machine Machine.Raw

def useful (k : Schema) (u f : IDs) :=
  decide (∃ y ∈ u, y ∈ f ∧ Fresh k u y)

def prune (k : Schema) (u : IDs) (c : Path.Frame) :=
  c.filter (useful k u)

theorem mem {k : Schema} {u : IDs} {c : Path.Frame} {f : IDs} :
    f ∈ prune k u c ↔ f ∈ c ∧ ∃ y ∈ u, y ∈ f ∧ Fresh k u y := by
  simp only [prune,useful,List.mem_filter,decide_eq_true_eq]

theorem old_key {k : Schema} {xs : List IDs} {i : Nat} {r : List Slot}
    (ord : Ordered k xs) (inside : i < xs.length) (st : Stored k xs (i+1) r)
    {g : IDs} (hg : g ∈ display r)
    {x y : Nat} (here : x ∈ arrived xs i) (head : Fresh k (arrived xs i) y)
    (member : y ∈ g) (key : k.key x = k.key y) : x ∈ g := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (clean_sub _ hg)
  obtain ⟨s,hs,h,_,_,fg⟩ := st a ha
  have small := Nat.lt_of_le_of_lt (Nat.le_of_lt_succ hs) inside
  rw [fg] at member ⊢
  obtain ⟨thenY,z,hz,fz,eq⟩ := frozen_iff.mp member
  have thenX : x ∈ arrived xs s := by
    rw [in_universe small]
    apply Nat.le_trans _ ((in_universe small).mp thenY)
    apply Nat.le_of_not_gt
    intro before
    have newer := ord.later y (arrived_sub xs s thenY) x (arrived_sub xs i here) key.symm before
    exact Nat.not_lt_of_ge (head x here key) newer
  exact frozen_iff.mpr ⟨thenX,z,hz,fz,key.trans eq⟩

theorem keeps_cover {k : Schema} {xs : List IDs} {p : Path.Input} {i : Nat} {r : List Slot}
    (ord : Ordered k xs) (born : p.born = birth xs)
    (inside : i < xs.length) (st : Stored k xs (i+1) r)
    (good : Path.OriginalAt p i (display r)) :
    Path.OriginalAt p i (prune k (arrived xs i) (display r)) := by
  refine ⟨List.Pairwise.filter _ good.1,fun f h => good.2.1 f (mem.mp h).1,?_⟩
  intro x
  constructor
  · intro hx
    rw [born,← in_universe inside] at hx
    obtain ⟨y,hy,ly,key⟩ := newest k hx
    have byBirth : p.born y ≤ i := by rw [born]; exact (in_universe inside).mp hy
    obtain ⟨g,hg,yg⟩ := (good.2.2 y).mp byBirth
    exact ⟨g,mem.mpr ⟨hg,y,hy,yg,ly⟩,old_key ord inside st hg hx ly yg key⟩
  · rintro ⟨g,hg,hx⟩
    exact (good.2.2 x).mpr ⟨g,(mem.mp hg).1,hx⟩

theorem useful_eq {k l : Schema} {u : IDs} (same : Match k l u) :
    useful k u = useful l u := by
  funext f
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨y,hy,h,ly⟩
    exact ⟨y,hy,h,(fresh_eq same hy).mp ly⟩
  · rintro ⟨y,hy,h,ly⟩
    exact ⟨y,hy,h,(fresh_eq same hy).mpr ly⟩

/-- A newly displayed nonempty surface always carries at least one
global head. No birth is lost and no retired file comes back. -/
theorem births {k : Schema} {u v : IDs} {r : List Slot} {now : Path.Frame}
    (priorSub : ∀ g ∈ display r, g ⊆ v) (sub : ∀ f ∈ now, f ⊆ u) (inc : v ⊆ u) :
    Path.New (prune k v (display r)) (prune k u (display (evolve k u r now))) =
      Path.New (display r) (display (evolve k u r now)) := by
  rw [Path.New,Path.New,prune,prune,List.filter_filter]
  apply List.filter_congr
  intro f hf
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq,useful]
  constructor
  · rintro ⟨no,⟨y,_,yf,fy⟩⟩ ⟨g,hg,eq⟩
    have yg := eq.1 y yf
    exact no ⟨g,mem.mpr ⟨hg,y,priorSub g hg yg,yg,earlier inc fy⟩,eq⟩
  · intro newHere
    have nf := display_new (Path.mem_new.mpr ⟨hf,newHere⟩)
    obtain ⟨g,hg,eq⟩ := List.mem_map.mp nf
    have ne := clean_nonempty hf
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil f ne
    rw [← eq] at hx
    obtain ⟨_,y,yg,fy,_⟩ := frozen_iff.mp hx
    have yu := sub g (Path.mem_new.mp hg).1 yg
    refine ⟨?_,⟨y,yu,?_,fy⟩⟩
    · rintro ⟨a,ha,same⟩
      exact newHere ⟨a,(mem.mp ha).1,same⟩
    · rw [← eq]
      exact frozen_iff.mpr ⟨yu,y,yg,fy,rfl⟩

#print axioms old_key
#print axioms keeps_cover
#print axioms births
end Ticket.LSM.Discard
