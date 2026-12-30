import DescriptorPlan

/-! What a file descriptor and its source list represent on disk. -/
namespace Ticket.LSM.Descriptor
open Machine Machine.Raw Machine.Whole Surface

def surviving (k : Schema) (u : IDs) (r : List Slot) :=
  r.filter (fun a => alive k u a.shadow)

/-- A list of handles in the same order as physical files. -/
def Describes (k : Schema) (ds : List File) (fs : Path.Frame) :=
  ∃ r, ds = table k r ∧ fs = r.map Slot.surface ∧ ∀ a ∈ r, payload k a.surface ⊆ a.shadow

theorem active_eq (k : Schema) (u : IDs) (r : List Slot) :
    active k u (table k r) = table k (surviving k u r) := by
  rw [active,table,List.filter_map]
  rfl

theorem alive_prior {k : Schema} {xs : List IDs} {i : Nat} {a : Slot}
    (ord : Ordered k xs) (old : Old k xs i a) :
    alive k (xs.take i).flatten a.shadow = Discard.useful k (xs.take i).flatten a.surface := by
  cases i with
  | zero =>
    obtain ⟨t,lt,_⟩ := old
    contradiction
  | succ i =>
    change alive k (arrived xs i) a.shadow = Discard.useful k (arrived xs i) a.surface
    obtain ⟨s,lt,h,sub,same,image⟩ := old
    rw [image]
    have within := grow (xs:=xs) (Nat.le_of_lt_succ lt)
    apply Bool.eq_iff_iff.mpr
    rw [alive_iff,Discard.useful,decide_eq_true_eq]
    constructor
    · rintro ⟨x,xH,live⟩
      have here := same.1 x xH
      exact ⟨x,within (sub here),frozen_iff.mpr ⟨sub here,x,here,earlier within live,rfl⟩,live⟩
    · rintro ⟨x,_,xf,live⟩
      have localLive : Fresh k (frozen k (arrived xs s) h) x := earlier (fun _ h => within (frozen_iff.mp h).1) live
      have key := fresh_image ord (arrived_sub xs s) sub xf localLive
      exact ⟨x,same.2 x key.1,live⟩

theorem visible_eq {k : Schema} {xs : List IDs} {i : Nat} {r : List Slot}
    (ord : Ordered k xs) (st : Stored k xs i r) (nd : (virtual r).flatten.Nodup) :
    Discard.prune k (xs.take i).flatten (display r) =
      (surviving k (xs.take i).flatten r).map Slot.surface := by
  rw [Discard.prune,clean_eq ord st nd,List.filter_filter,List.filter_map,surviving]
  apply congrArg (List.map Slot.surface)
  apply List.filter_congr
  intro a ha
  rw [alive_prior (a:=a) ord (st _ ha)]
  simp only [Function.comp_apply]
  by_cases live : Discard.useful k (xs.take i).flatten a.surface = true
  · have useful := of_decide_eq_true live
    obtain ⟨x,_,mem,_⟩ := useful
    have ne : a.surface ≠ [] := by intro empty; rw [empty] at mem; contradiction
    rw [live,decide_eq_true ne]
    rfl
  · simp [Bool.eq_false_iff.mpr live]

theorem describes {k : Schema} {xs : List IDs} {i : Nat} {r : List Slot}
    (ord : Ordered k xs) (st : Stored k xs i r) (nd : (virtual r).flatten.Nodup) :
    Describes k (active k (xs.take i).flatten (table k r))
      (Discard.prune k (xs.take i).flatten (display r)) :=
  ⟨_,active_eq _ _ _,visible_eq ord st nd,
    fun _ h => in_shadow ord st (List.mem_filter.mp h).1⟩

theorem Old.shadow_mem {k : Schema} {xs : List IDs} {i : Nat} {a : Slot}
    (old : Old k xs i a) : a.shadow ⊆ (xs.take i).flatten := by
  obtain ⟨t,lt,_,sub,eq,_⟩ := old
  intro x hx
  obtain ⟨b,hb,xb⟩ := List.mem_flatten.mp (sub (eq.1 x hx))
  exact List.mem_flatten.mpr ⟨b,(List.take_sublist_take_left lt).subset hb,xb⟩

theorem Old.was_live {k : Schema} {xs : List IDs} {i : Nat} {a : Slot}
    (_old : Old k xs i a) (present : alive k (arrived xs i) a.shadow = true) :
    alive k (xs.take i).flatten a.shadow = true := by
  obtain ⟨x,hx,live⟩ := alive_iff.mp present
  have sub : (xs.take i).flatten ⊆ arrived xs i := by
    intro y hy
    obtain ⟨b,hb,yb⟩ := List.mem_flatten.mp hy
    exact List.mem_flatten.mpr ⟨b,(List.take_sublist_take_left (Nat.le_succ i)).subset hb,yb⟩
  exact alive_iff.mpr ⟨x,hx,earlier sub live⟩

section
variable {k : Schema} {xs : List IDs} {i : Nat} {r : List Slot} {V : Path.Frame}
    (ok : Ready k xs i r V) {H : IDs} (hH : H ∈ V)
include ok hH

theorem Ready.read_slots :
    Retirement.sources (payload k) (Discard.prune k (xs.take i).flatten (display r))
        (frozen k (arrived xs i) H) =
      (r.filter (source k (arrived xs i) H ∘ ofSlot k)).map Slot.surface := by
  · rw [Retirement.sources,visible_eq ok.ordered ok.stored ok.previous,
      List.filter_map,surviving,List.filter_filter]
    apply congrArg (List.map Slot.surface)
    apply List.filter_congr
    intro a ha
    have old : Old k xs i a := ok.stored a ha
    have eq := source_iff ok.ordered old (ok.old _ ha) ok.partition hH (ok.contains _ hH)
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨fun h => eq.mpr h.1,
      fun h => ⟨eq.mp h,old.was_live (Bool.and_eq_true _ _ |>.mp h).2⟩⟩

theorem Ready.reads :
    Describes k (inputs k (arrived xs i) (table k r) H)
      (Retirement.sources (payload k) (Discard.prune k (xs.take i).flatten (display r))
        (frozen k (arrived xs i) H)) := by
  let p := source k (arrived xs i) H ∘ ofSlot k
  refine ⟨r.filter p,?_,ok.read_slots hH,?_⟩
  · rw [inputs,table,List.filter_map]
    rfl
  · exact fun _ h => in_shadow ok.ordered ok.stored (List.mem_filter.mp h).1

omit hH in
theorem Ready.after :
    Describes k (active k (arrived xs i) (next k (arrived xs i) (table k r) V))
      (Discard.prune k (arrived xs i) (display (evolve k (arrived xs i) r V))) := by
  rw [ok.next_table]
  apply describes (i:=i+1) ok.ordered (store ok.stored ok.contains)
  rw [shadow_eq]
  exact ok.partition

omit hH in
theorem Ready.writes :
    (builds k (arrived xs i) (table k r) V).map (frozen k (arrived xs i)) =
      Path.New (Discard.prune k (xs.take i).flatten (display r))
        (Discard.prune k (arrived xs i) (display (evolve k (arrived xs i) r V))) := by
  have prior : ∀ f ∈ display r, f ⊆ (xs.take i).flatten := by
    intro f hf
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (clean_sub _ hf)
    exact Old.member (a:=a) (ok.stored _ ha)
  have inc : (xs.take i).flatten ⊆ arrived xs i := by
    intro y hy
    obtain ⟨b,hb,yb⟩ := List.mem_flatten.mp hy
    exact List.mem_flatten.mpr ⟨b,(List.take_sublist_take_left (Nat.le_succ i)).subset hb,yb⟩
  rw [Discard.births prior ok.contains inc]
  exact ok.builds_eq
end

#print axioms visible_eq
#print axioms Ready.reads
#print axioms Ready.after
#print axioms Ready.writes
end Ticket.LSM.Descriptor
