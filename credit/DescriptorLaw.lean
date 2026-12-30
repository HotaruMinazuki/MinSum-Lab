import ShadowController

/-! A file descriptor records a virtual file identity and the number
of rows physically present. Old surfaces are proof witnesses only. -/
namespace Ticket.LSM.Descriptor
open Machine Machine.Raw Machine.Whole Surface

def heads (k : Schema) (u H : IDs) := H.filter (fun x => decide (Fresh k u x))

theorem mem_heads {k : Schema} {u H : IDs} {x : Nat} :
    x ∈ heads k u H ↔ x ∈ H ∧ Fresh k u x := by simp [heads]

theorem perm_of_same {a b : IDs} (na : a.Nodup) (nb : b.Nodup) (same : Path.Same a b) :
    a.Perm b := by
  apply List.perm_iff_count.mpr
  intro x
  have iff : x ∈ a ↔ x ∈ b := ⟨same.1 _,same.2 _⟩
  simp only [count_once na,count_once nb,iff]

theorem same_by_count {a b : IDs} (na : a.Nodup) (nb : b.Nodup)
    (sub : a ⊆ b) (size : a.length = b.length) : Path.Same a b := by
  let p := fun x => decide (x ∈ a)
  have eq : Path.Same a (b.filter p) := by
    simp only [Path.Same,List.mem_filter,p,decide_eq_true_eq]
    exact ⟨fun x hx => ⟨sub hx,hx⟩,fun _ h => h.2⟩
  have same := (perm_of_same na (List.Pairwise.filter _ nb) eq).length_eq
  have all := List.length_filter_eq_length_iff.mp (same.symm.trans size)
  exact ⟨fun _ h => sub h,fun x h => of_decide_eq_true (all x h)⟩

theorem sub_of_member {V : Path.Frame} {H : IDs} (nd : V.flatten.Nodup)
    (hH : H ∈ V) : H.Nodup := by
  obtain ⟨a,b,eq⟩ := List.mem_iff_append.mp hH
  rw [eq,List.flatten_append,List.flatten_cons] at nd
  exact (List.pairwise_append.mp (List.pairwise_append.mp nd).2.1).1

theorem frozen_rows {k : Schema} {xs : List IDs} {u H : IDs}
    (ord : Ordered k xs) (all : u ⊆ xs.flatten) (sub : H ⊆ u) :
    Path.Same (payload k (frozen k u H)) (heads k u H) := by
  constructor
  · intro x hx
    obtain ⟨here,live⟩ := mem_payload.mp hx
    exact mem_heads.mpr (fresh_image ord all sub here live)
  · intro x hx
    obtain ⟨here,live⟩ := mem_heads.mp hx
    exact mem_payload.mpr ⟨frozen_iff.mpr ⟨sub here,x,here,live,rfl⟩,
      earlier (fun _ h => (frozen_iff.mp h).1) live⟩

/-- A stored file was last built at a strictly earlier step. -/
def Old (k : Schema) (xs : List IDs) (i : Nat) (a : Slot) :=
  ∃ t < i, ∃ h : IDs, h ⊆ arrived xs t ∧ Path.Same a.shadow h ∧
    a.surface = frozen k (arrived xs t) h

section
variable {k : Schema} {xs : List IDs} {i : Nat} {a : Slot}
    (ord : Ordered k xs) (old : Old k xs i a)
include ord old

theorem Old.current :
    Path.Same (heads k (arrived xs i) (payload k a.surface))
      (heads k (arrived xs i) a.shadow) := by
  obtain ⟨t,lt,h,sub,same,image⟩ := old
  rw [image]
  have rows := frozen_rows ord (arrived_sub xs t) sub
  constructor
  · intro x hx
    obtain ⟨here,live⟩ := mem_heads.mp hx
    exact mem_heads.mpr ⟨same.2 x (mem_heads.mp (rows.1 x here)).1,live⟩
  · intro x hx
    obtain ⟨here,live⟩ := mem_heads.mp hx
    have earlierLive := earlier (grow (Nat.le_of_lt lt)) live
    exact mem_heads.mpr ⟨rows.2 x (mem_heads.mpr ⟨same.1 x here,earlierLive⟩),live⟩

omit ord in
theorem Old.nodup (u : valid xs) : (payload k a.surface).Nodup := by
  obtain ⟨t,_,_,_,_,image⟩ := old
  rw [image]
  exact List.Pairwise.filter _ (List.Pairwise.filter _ (arrived_nd u t))

theorem Old.current_count (u : valid xs) (nd : a.shadow.Nodup) :
    (heads k (arrived xs i) (payload k a.surface)).length =
      (heads k (arrived xs i) a.shadow).length :=
  (perm_of_same (List.Pairwise.filter _ (old.nodup u)) (List.Pairwise.filter _ nd)
    (old.current ord)).length_eq

/-- If old materialized rows are all still current, no key in that
file was updated after its build. Its logical closure at this step is
therefore unchanged. -/
theorem Old.recover (inside : i < xs.length)
    (live : ∀ y ∈ payload k a.surface, Fresh k (arrived xs i) y) :
    Path.Same a.surface (frozen k (arrived xs i) (payload k a.surface)) := by
  obtain ⟨t,lt,h,sub,_,image⟩ := old
  have early : t < xs.length := by omega
  rw [image] at live ⊢
  have rows := frozen_rows ord (arrived_sub xs t) sub
  constructor
  · intro x hx
    obtain ⟨here,y,yh,fy,key⟩ := frozen_iff.mp hx
    have row := rows.2 y (mem_heads.mpr ⟨yh,fy⟩)
    exact frozen_iff.mpr ⟨grow (Nat.le_of_lt lt) here,y,row,live y row,key⟩
  · intro x hx
    obtain ⟨here,y,row,fy,key⟩ := frozen_iff.mp hx
    obtain ⟨yh,thenLive⟩ := mem_heads.mp (rows.1 y row)
    have byBirth := (in_universe early).mp (sub yh)
    have before : x ∈ arrived xs t := by
      rw [in_universe early]
      apply Nat.le_trans _ byBirth
      apply Nat.le_of_not_gt
      intro after
      have newer := ord.later y (arrived_sub xs t (sub yh)) x (arrived_sub xs i here) key.symm after
      exact Nat.not_lt_of_ge (fy x here key) newer
    exact frozen_iff.mpr ⟨before,y,yh,thenLive,key⟩
end


theorem closure {k : Schema} {u f g : IDs} (same : Path.Same (heads k u f) (heads k u g)) :
    Path.Same (frozen k u f) (frozen k u g) := by
  constructor
  · intro x hx
    obtain ⟨here,y,yf,fy,key⟩ := frozen_iff.mp hx
    exact frozen_iff.mpr ⟨here,y,(mem_heads.mp
      (same.1 y (mem_heads.mpr ⟨yf,fy⟩))).1,fy,key⟩
  · intro x hx
    obtain ⟨here,y,yg,fy,key⟩ := frozen_iff.mp hx
    exact frozen_iff.mpr ⟨here,y,(mem_heads.mp
      (same.2 y (mem_heads.mpr ⟨yg,fy⟩))).1,fy,key⟩

theorem Old.match_iff {k : Schema} {xs : List IDs} {i : Nat} {a : Slot} {H : IDs}
    (ord : Ordered k xs) (old : Old k xs i a) (inside : i < xs.length)
    (sub : H ⊆ arrived xs i) :
    Path.Same a.surface (frozen k (arrived xs i) H) ↔
      Path.Same (payload k a.surface) (heads k (arrived xs i) H) := by
  constructor
  · intro both
    have eq : Path.Same (payload k a.surface) (payload k (frozen k (arrived xs i) H)) :=
      ⟨fun _ h => Retirement.physical_rows k _ _ both h,
        fun _ h => Retirement.physical_rows k _ _ both.symm h⟩
    exact eq.trans (frozen_rows ord (arrived_sub xs i) sub)
  · intro same
    have live := fun y hy => (mem_heads.mp (same.1 y hy)).2
    apply (old.recover ord inside live).trans
    apply closure
    exact ⟨fun y hy => same.1 y (mem_heads.mp hy).1,
      fun y hy => mem_heads.mpr ⟨same.2 y hy,(mem_heads.mp hy).2⟩⟩

structure File where
  members : IDs
  stored : Nat
deriving Repr, DecidableEq

def ofSlot (k : Schema) (a : Slot) : File := ⟨a.shadow,(payload k a.surface).length⟩

/-- The virtual set is a handle into the controller. No data field stores
the expanded logical cover or the physical rows. -/
def fits (k : Schema) (u H : IDs) (d : File) :=
  picked d.members H && decide ((heads k u d.members).length = d.stored ∧
    d.stored = (heads k u H).length)

theorem fits_iff {k : Schema} {xs : List IDs} {i : Nat} {a : Slot} {V : Path.Frame} {H : IDs}
    (ord : Ordered k xs) (valid : Raw.valid xs) (inside : i < xs.length)
    (old : Old k xs i a) (priorND : a.shadow.Nodup)
    (intact : Intact a.shadow V) (nd : V.flatten.Nodup) (hH : H ∈ V)
    (sub : H ⊆ arrived xs i) (present : heads k (arrived xs i) H ≠ []) :
    fits k (arrived xs i) H (ofSlot k a) = true ↔
      Path.Same a.surface (frozen k (arrived xs i) H) := by
  rw [old.match_iff ord inside sub]
  simp only [fits,ofSlot,Bool.and_eq_true,decide_eq_true_eq]
  have size := old.current_count ord valid priorND
  have targetND : (heads k (arrived xs i) H).Nodup :=
    List.Pairwise.filter _ (sub_of_member nd hH)
  constructor
  · rintro ⟨pick,all,total⟩
    have within := picked_all nd intact hH pick
    have fresh := List.length_filter_eq_length_iff.mp (size.trans all)
    apply same_by_count (old.nodup valid) targetND _ total
    intro x hx
    have live : Fresh k (arrived xs i) x := of_decide_eq_true (fresh x hx)
    have here := (mem_heads.mp ((old.current ord).1 x (mem_heads.mpr ⟨hx,live⟩))).1
    exact mem_heads.mpr ⟨within here,live⟩
  · intro same
    have all : heads k (arrived xs i) (payload k a.surface) = payload k a.surface := by
      exact List.filter_eq_self.mpr (fun x hx => decide_eq_true (mem_heads.mp (same.1 x hx)).2)
    have count := (perm_of_same (old.nodup valid) targetND same).length_eq
    refine ⟨?_,size.symm.trans (congrArg List.length all),count⟩
    obtain ⟨x,xH⟩ := List.exists_mem_of_ne_nil _ present
    have own := same.2 x xH
    have source := (old.current ord).1 x (mem_heads.mpr ⟨own,(mem_heads.mp xH).2⟩)
    exact (picked_iff nd intact hH).mpr ⟨x,(mem_heads.mp source).1,(mem_heads.mp xH).1⟩

#print axioms frozen_rows
#print axioms Old.current
#print axioms Old.recover
#print axioms Old.match_iff
#print axioms fits_iff
end Ticket.LSM.Descriptor
