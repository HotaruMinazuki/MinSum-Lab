import DescriptorLaw

/-! Descriptor predicates avoid reading even a fully stale source.
They select exactly the whole-file scans counted by Retirement.actual. -/
namespace Ticket.LSM.Descriptor
open Machine Machine.Raw Machine.Whole Surface

def alive (k : Schema) (u H : IDs) := decide (heads k u H ≠ [])

def source (k : Schema) (u H : IDs) (d : File) :=
  picked d.members H && alive k u d.members

theorem alive_iff {k : Schema} {u H : IDs} :
    alive k u H = true ↔ ∃ x ∈ H, Fresh k u x := by
  simp only [alive,decide_eq_true_eq]
  constructor
  · intro ne
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ ne
    exact ⟨x,mem_heads.mp hx⟩
  · rintro ⟨x,here,live⟩ empty
    have mem := mem_heads.mpr ⟨here,live⟩
    rw [empty] at mem
    contradiction

theorem alive_image {k : Schema} {u H : IDs} (sub : H ⊆ u) :
    alive k u H = true ↔ frozen k u H ≠ [] := by
  constructor
  · intro active empty
    obtain ⟨x,hx,live⟩ := alive_iff.mp active
    have present := frozen_iff.mpr ⟨sub hx,x,hx,live,rfl⟩
    rw [empty] at present
    contradiction
  · intro ne
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ ne
    obtain ⟨_,y,hy,live,_⟩ := frozen_iff.mp hx
    exact alive_iff.mpr ⟨y,hy,live⟩

theorem Old.member {k : Schema} {xs : List IDs} {i : Nat} {a : Slot}
    (old : Old k xs i a) : a.surface ⊆ (xs.take i).flatten := by
  obtain ⟨t,lt,_,_,_,image⟩ := old
  rw [image]
  intro x hx
  obtain ⟨b,hb,xb⟩ := List.mem_flatten.mp (frozen_iff.mp hx).1
  exact List.mem_flatten.mpr ⟨b,(List.take_sublist_take_left lt).subset hb,xb⟩

theorem Old.useful {k : Schema} {xs : List IDs} {i : Nat} {a : Slot}
    (ord : Ordered k xs) (old : Old k xs i a) :
    alive k (arrived xs i) a.shadow = Discard.useful k (arrived xs i) a.surface := by
  apply Bool.eq_iff_iff.mpr
  rw [alive_iff,Discard.useful,decide_eq_true_eq]
  have within : a.surface ⊆ arrived xs i := fun _ h =>
    List.mem_flatten.mpr (by
      obtain ⟨b,hb,xb⟩ := List.mem_flatten.mp (old.member h)
      exact ⟨b,(List.take_sublist_take_left (Nat.le_succ i)).subset hb,xb⟩)
  constructor
  · rintro ⟨x,here,live⟩
    have row := (mem_heads.mp ((old.current ord).2 x (mem_heads.mpr ⟨here,live⟩))).1
    have mem := (mem_payload.mp row).1
    exact ⟨x,within mem,mem,live⟩
  · rintro ⟨x,_,mem,live⟩
    have row := mem_payload.mpr ⟨mem,earlier within live⟩
    exact ⟨x,mem_heads.mp ((old.current ord).1 x (mem_heads.mpr ⟨row,live⟩))⟩

theorem source_iff {k : Schema} {xs : List IDs} {i : Nat} {a : Slot}
    {V : Path.Frame} {H : IDs} (ord : Ordered k xs) (old : Old k xs i a)
    (intact : Intact a.shadow V) (nd : V.flatten.Nodup)
    (hH : H ∈ V) (sub : H ⊆ arrived xs i) :
    source k (arrived xs i) H (ofSlot k a) = true ↔
      Retirement.Hit (payload k) a.surface (frozen k (arrived xs i) H) := by
  simp only [source,ofSlot,Bool.and_eq_true,alive_iff]
  have rows := frozen_rows ord (arrived_sub xs i) sub
  constructor
  · rintro ⟨pick,x,hx,live⟩
    have all := picked_all nd intact hH pick
    have prior := (mem_heads.mp ((old.current ord).2 x (mem_heads.mpr ⟨hx,live⟩))).1
    exact ⟨x,prior,rows.2 x (mem_heads.mpr ⟨all hx,live⟩)⟩
  · rintro ⟨x,prior,current⟩
    obtain ⟨here,live⟩ := mem_heads.mp (rows.1 x current)
    have fromOld := (mem_heads.mp ((old.current ord).1 x (mem_heads.mpr ⟨prior,live⟩))).1
    exact ⟨(picked_iff nd intact hH).mpr ⟨x,fromOld,here⟩,x,fromOld,live⟩

theorem batch_iff {k : Schema} {xs : List IDs} {u H part : IDs} {V : Path.Frame}
    (ord : Ordered k xs) (all : u ⊆ xs.flatten) (intact : Intact part V)
    (nd : V.flatten.Nodup) (hH : H ∈ V) (sub : H ⊆ u) :
    (picked part H && alive k u part) = true ↔ Touches k part (frozen k u H) := by
  simp only [Bool.and_eq_true,alive_iff]
  have rows := frozen_rows ord all sub
  constructor
  · rintro ⟨pick,x,hx,live⟩
    have all := picked_all nd intact hH pick
    exact ⟨x,hx,rows.2 x (mem_heads.mpr ⟨all hx,live⟩)⟩
  · rintro ⟨x,prior,current⟩
    obtain ⟨here,live⟩ := mem_heads.mp (rows.1 x current)
    exact ⟨(picked_iff nd intact hH).mpr ⟨x,prior,here⟩,x,prior,live⟩

/-- Equal nonempty images of distinct slots would give one physical
version two separate virtual owners. Thus cleaning only drops empties. -/
theorem clean_eq {k : Schema} {xs : List IDs} {i : Nat} {r : List Slot}
    (ord : Ordered k xs) (stored : Stored k xs i r) (nd : (virtual r).flatten.Nodup) :
    display r = (r.map Slot.surface).filter (fun f => decide (f ≠ [])) := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    have st : Stored k xs i r := fun b h => stored b (List.mem_cons_of_mem a h)
    change (a.shadow ++ (virtual r).flatten).Nodup at nd
    obtain ⟨_,tail,sep⟩ := List.pairwise_append.mp nd
    have eq := ih st tail
    unfold display at eq ⊢
    rw [List.map_cons,clean,List.filter_cons]
    by_cases empty : a.surface = []
    · simp [empty,eq]
    · have unique : ¬Path.Seen a.surface (clean (r.map Slot.surface)) := by
        rintro ⟨g,hg,same⟩
        obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (clean_sub _ hg)
        obtain ⟨x,row⟩ := List.exists_mem_of_ne_nil _ (payload_nonempty (k:=k) empty)
        have here := in_shadow ord stored List.mem_cons_self row
        have there := in_shadow ord st hb (Retirement.physical_rows k _ _ same row)
        exact sep x here x (List.mem_flatten.mpr ⟨b.shadow,List.mem_map_of_mem hb,there⟩) rfl
      rw [if_neg (not_or_intro empty unique),if_pos (decide_eq_true empty),eq]

#print axioms source_iff
#print axioms batch_iff
#print axioms clean_eq
end Ticket.LSM.Descriptor
