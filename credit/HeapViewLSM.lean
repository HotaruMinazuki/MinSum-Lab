import HeapView
import LSMStream

/-! Reordering files does not change LSM projections as sets of lists.
Frozen surfaces have a canonical order inherited from the arrival stream.
The proof also handles repeated surfaces and empty projections. -/
namespace Ticket.Machine.Leftist.View
open LSM

theorem sublist_filter {u a : IDs} (sub : a.Sublist u) (nd : u.Nodup) :
    u.filter (fun x => decide (x ∈ a)) = a := by
  induction sub with
  | slnil => rfl
  | @cons a u x sub ih =>
    obtain ⟨none,tail⟩ := List.nodup_cons.mp nd
    have miss : x ∉ a := fun h => none (sub.subset h)
    simp [miss,ih tail]
  | @cons₂ a u x sub ih =>
    obtain ⟨none,tail⟩ := List.nodup_cons.mp nd
    have later : u.filter (fun v => decide (v ∈ x::a)) =
        u.filter (fun v => decide (v ∈ a)) := by
      apply List.filter_congr
      intro v hv
      have ne : v ≠ x := fun e => none (e ▸ hv)
      simp [ne]
    rw [List.filter_cons,if_pos (by simp),later,ih tail]

theorem sublist_equal {u a b : IDs} (nd : u.Nodup) (f : a.Sublist u) (g : b.Sublist u)
    (eq : Path.Same a b) : a = b := by
  have same : u.filter (fun x => decide (x ∈ a)) = u.filter (fun x => decide (x ∈ b)) :=
    List.filter_congr fun x _ => decide_eq_decide.mpr ⟨eq.1 x,eq.2 x⟩
  rw [sublist_filter f nd,sublist_filter g nd] at same
  exact same

def Canonical (u : IDs) (r : List LSM.Slot) := ∀ a ∈ r, a.surface.Sublist u

theorem canonical_next {u v : IDs} {r : List LSM.Slot} (old : Canonical u r) (sub : v.Sublist u)
    (k : Schema) (now : Path.Frame) : Canonical u (evolve k v r now) := by
  intro a ha
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp ha
  cases h : LSM.prior r f with
  | none =>
    simp only [attach,h]
    exact List.filter_sublist.trans sub
  | some b =>
    simp only [attach,h]
    exact old b (prior_some h).1

theorem display_mem {u : IDs} {r : List LSM.Slot} (nd : u.Nodup) (can : Canonical u r)
    (f : IDs) : f ∈ LSM.display r ↔ f ∈ r.map LSM.Slot.surface ∧ f ≠ [] := by
  refine ⟨fun h => ⟨clean_sub _ h,clean_nonempty h⟩,?_⟩
  rintro ⟨mem,ne⟩
  obtain ⟨g,hg,eq⟩ := clean_seen mem ne
  have normal : ∀ h ∈ r.map LSM.Slot.surface, h.Sublist u := by
    intro h hh
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hh
    exact can a ha
  have same := sublist_equal nd (normal f mem) (normal g (clean_sub _ hg)) eq
  exact same.symm ▸ hg

theorem file_nodup {c : Path.Frame} (ok : Path.Unique c) : c.Nodup :=
  List.Pairwise.imp (S:=fun f g => f ≠ g)
    (fun {f g} h eq => h (by subst g; exact Path.Same.refl f)) ok

theorem unique_count {α : Type} [DecidableEq α] {c : List α} (ok : c.Nodup) (f : α) :
    c.count f = if f ∈ c then 1 else 0 := by
  induction c with
  | nil => simp
  | cons g gs ih =>
    obtain ⟨head,tail⟩ := List.nodup_cons.mp ok
    by_cases e : f = g
    · subst f
      have no : g ∉ gs := head
      simp [List.count_eq_zero.mpr no]
    · simp [List.count_cons,e,Ne.symm e,ih tail]

theorem display_perm {u : IDs} {r s : List LSM.Slot} (nd : u.Nodup) (can : Canonical u r)
    (perm : r.Perm s) : (LSM.display r).Perm (LSM.display s) := by
  have other : Canonical u s := fun a ha => can a (perm.symm.subset ha)
  apply List.perm_iff_count.mpr
  intro f
  have left : Path.Unique (LSM.display r) := clean_unique _
  have right : Path.Unique (LSM.display s) := clean_unique _
  rw [unique_count (file_nodup left),unique_count (file_nodup right)]
  simp only [display_mem nd can,display_mem nd other,(perm.map LSM.Slot.surface).mem_iff]

theorem one_slot {r : List LSM.Slot} (unique : Path.Unique (virtual r))
    {a b : LSM.Slot} (ha : a ∈ r) (hb : b ∈ r) (eq : Path.Same a.shadow b.shadow) : a = b := by
  induction r with
  | nil => contradiction
  | cons x r ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp unique
    rcases List.mem_cons.mp ha with rfl|a'
    · rcases List.mem_cons.mp hb with rfl|b'
      · rfl
      · exact False.elim (head _ (List.mem_map_of_mem b') eq)
    · rcases List.mem_cons.mp hb with rfl|b'
      · exact False.elim (head _ (List.mem_map_of_mem a') eq.symm)
      · exact ih tail a' b'

theorem prior_eq {r s : List LSM.Slot} (perm : r.Perm s) (ok : Path.Unique (virtual s))
    (f : IDs) : LSM.prior r f = LSM.prior s f := by
  cases h : LSM.prior r f with
  | none =>
    cases g : LSM.prior s f with
    | none => rfl
    | some b =>
      have hit := prior_some g
      exact False.elim (prior_none h ⟨_,List.mem_map_of_mem (perm.symm.subset hit.1),hit.2⟩)
  | some a =>
    have hit := prior_some h
    cases g : LSM.prior s f with
    | none => exact False.elim (prior_none g ⟨_,List.mem_map_of_mem (perm.subset hit.1),hit.2⟩)
    | some b =>
      have found := prior_some g
      exact congrArg some (one_slot ok (perm.subset hit.1) found.1 (hit.2.symm.trans found.2))

theorem evolve_perm {r s : List LSM.Slot} (perm : r.Perm s) (ok : Path.Unique (virtual s))
    {a b : Path.Frame} (same : a.Perm b) (k : Schema) (u : IDs) :
    (evolve k u r a).Perm (evolve k u s b) := by
  have maps : attach k u r = attach k u s := by
    funext f
    simp only [attach,prior_eq perm ok f]
  rw [evolve,evolve,maps]
  exact same.map _

theorem Reorder.projectFrom {as bs : List Path.Frame} (eq : Reorder as bs)
    {xs : List IDs} (u : Raw.valid xs) (k : Schema) (i : Nat)
    (uniq : ∀ f ∈ bs, Path.Unique f)
    {r s : List LSM.Slot} (perm : r.Perm s) (ok : Path.Unique (virtual s))
    (can : Canonical xs.flatten r) :
    Reorder (LSM.projectFrom k xs i r as) (LSM.projectFrom k xs i s bs) := by
  induction eq generalizing i r s with
  | nil => exact .nil
  | @cons a b _ _ now rest ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp uniq
    have sub : (Raw.arrived xs i).Sublist xs.flatten := by
      have split := congrArg List.flatten (List.take_append_drop (i+1) xs)
      rw [List.flatten_append] at split
      rw [← split]
      exact List.sublist_append_left _ _
    have next := evolve_perm perm ok now k (Raw.arrived xs i)
    have normal := canonical_next can sub k a
    rw [LSM.projectFrom,LSM.projectFrom]
    exact .cons (display_perm u normal next)
      (ih _ tail next (by rw [shadow_eq]; exact head) normal)

theorem Reorder.project {as bs : List Path.Frame} (eq : Reorder as bs)
    {xs : List IDs} (u : Raw.valid xs) (k : Schema) (good : Raw.Covers xs bs) :
    Reorder (LSM.project k xs as) (LSM.project k xs bs) := by
  apply eq.projectFrom u k 0 _ List.Perm.nil List.Pairwise.nil (by intro a h; contradiction)
  intro f hf
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hf
  exact (good.2 i hi).1

theorem Reorder.localBuild {as bs : List Path.Frame} (eq : Reorder as bs) (k : Schema)
    (p : Nat → Nat → Nat) (i : Nat) {x y : Path.Frame} (prev : x.Perm y) :
    LSM.buildFrom k p i x as = LSM.buildFrom k p i y bs := by
  induction eq generalizing i x y with
  | nil => rfl
  | cons now _ ih =>
    rw [LSM.buildFrom,LSM.buildFrom,total_perm _ (new_perm prev now),ih _ now]

theorem Reorder.lsmScore {as bs : List Path.Frame} (eq : Reorder as bs)
    (k : Schema) (p : Nat → Nat → Nat) (q : Nat) :
    LSM.score k p q as = LSM.score k p q bs := by
  rw [LSM.score,LSM.score,eq.localBuild k p 0 List.Perm.nil,eq.reads]

#print axioms display_perm
#print axioms evolve_perm
#print axioms Reorder.project
#print axioms Reorder.lsmScore
end Ticket.Machine.Leftist.View

