import HeapView

/-! A merge moves a whole previous file or the entire new batch into
a single successor. This combinatorial statement uses neither prices
decreasing nor assumptions about deadlines. Zero roots require an
explicit structural invariant to rule out losing a residual heap. -/
namespace Ticket.Machine.Whole
open Leftist

def Clean (bs : List Bank) := ∀ b ∈ bs, b.root.mass = 0 → b.rest = []

theorem clean_scale {bs : List Bank} (ok : Clean bs) {k : Nat} (pos : 0 < k) :
    Clean (bs.map (Scale.bank k)) := by
  intro c hc
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
  intro zero
  change b.root.mass * k = 0 at zero
  have mass0 := (Nat.mul_eq_zero.mp zero).resolve_right (Nat.ne_of_gt pos)
  change b.rest.map (Scale.chunk k) = []
  rw [ok b hb mass0,List.map_nil]

theorem clean_after {bs : List Bank} (ok : Clean bs) (t : Nat) (fresh : IDs)
    (p : Nat → Nat) : Clean (execute t p fresh bs) := by
  let a := takeAll t fresh bs
  let r := a.root p t
  have idle : Clean a.idle := fun b hb => ok b ((Stack.idle_info t fresh bs).1.subset hb)
  change Clean (assemble r a.pool a.idle)
  rw [assemble]
  split
  · split
    · exact idle
    · intro b hb
      rcases List.mem_cons.mp hb with rfl|mem
      · exact fun _ => rfl
      · exact idle b mem
  · next pos =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl|mem
    · exact fun zero => False.elim (pos zero)
    · exact idle b (outside.mp mem).1

theorem no_pool {bs : List Bank} (ok : Clean bs) (t : Nat) (fresh : IDs) :
    (takeAll t fresh bs).carry = 0 → (takeAll t fresh bs).pool = [] := by
  induction bs with
  | nil => exact fun _ => rfl
  | cons b bs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ok
    have h : (Harvest.wake t b).carry = 0 → (Harvest.wake t b).pool = [] := by
      rw [Harvest.wake]
      split
      · exact fun _ => rfl
      · split
        · exact fun _ => rfl
        · intro zero
          change later t b.rest = []
          rw [head zero]; rfl
    simp only [takeAll,Harvest.plus,List.append_eq_nil_iff]
    intro pair
    exact ⟨h (by omega),ih tail (by omega)⟩

def Gathered (f : Chunk) (a : Harvest) := f.xs ⊆ a.stacked ∨ f ∈ a.saved

theorem wake_whole (t : Nat) {b : Bank} {f : Chunk} (mem : f ∈ b.files) :
    Gathered f (Harvest.wake t b) := by
  rw [Harvest.wake]
  split
  · exact Or.inl (fun _ h => List.mem_append_left _ (contents_mem mem h))
  · split
    · right
      simp only [Harvest.saved,List.nil_append,files_cons,files_nil,List.append_nil]
      exact mem
    · rcases List.mem_cons.mp mem with rfl|outer
      · left
        intro x hx
        rcases List.mem_append.mp hx with root|pre
        · exact List.mem_append_right _ root
        · exact List.mem_append_left _ (List.mem_append_left _ pre)
      · rcases List.mem_append.mp ((maturity_perm t b.rest).mem_iff.mpr outer) with ripe|late
        · exact Or.inl (fun _ h =>
            List.mem_append_left _ (List.mem_append_right _ (contents_mem ripe h)))
        · exact Or.inr (List.mem_append_left _ late)

theorem core_left (a b : Harvest) : a.stacked ⊆ (a.plus b).stacked := by
  intro x h
  rcases List.mem_append.mp h with left|right
  · exact List.mem_append_left _ (List.mem_append_left _ left)
  · exact List.mem_append_right _ (List.mem_append_left _ right)

theorem core_right (a b : Harvest) : b.stacked ⊆ (a.plus b).stacked := by
  intro x h
  rcases List.mem_append.mp h with left|right
  · exact List.mem_append_left _ (List.mem_append_right _ left)
  · exact List.mem_append_right _ (List.mem_append_right _ right)

theorem gathered_plus {a b : Harvest} {f : Chunk} (old : Gathered f a ∨ Gathered f b) :
    Gathered f (a.plus b) := by
  rcases old with (left|saved)|(right|saved)
  · exact Or.inl (List.Subset.trans left (core_left _ _))
  · exact Or.inr ((saved_perm a b).mem_iff.mpr (List.mem_append_left _ saved))
  · exact Or.inl (List.Subset.trans right (core_right _ _))
  · exact Or.inr ((saved_perm a b).mem_iff.mpr (List.mem_append_right _ saved))

theorem take_whole (t : Nat) (fresh : IDs) (bs : List Bank) :
    fresh ⊆ (takeAll t fresh bs).stacked ∧
    ∀ f ∈ files bs, Gathered f (takeAll t fresh bs) := by
  induction bs with
  | nil => exact ⟨fun _ h => List.mem_append_left _ h,by simp⟩
  | cons b bs ih =>
    rw [takeAll]
    refine ⟨List.Subset.trans ih.1 (core_right _ _),?_⟩
    intro f hf
    change f ∈ b.files ++ files bs at hf
    apply gathered_plus
    exact (List.mem_append.mp hf).imp (wake_whole t) (ih.2 f)

def Intact (part : IDs) (after : Path.Frame) :=
  part ≠ [] → ∃ g ∈ after, part ⊆ g

def Coarsens (before after : Path.Frame) := ∀ f ∈ before, Intact f after

theorem Intact.sub {f g : IDs} {B : Path.Frame} (old : Intact g B) (sub : f ⊆ g) :
    Intact f B := by
  intro nonempty
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ nonempty
  have ne : g ≠ [] := fun nil => by have := sub hx; simp [nil] at this
  obtain ⟨h,mem,bigger⟩ := old ne
  exact ⟨h,mem,List.Subset.trans sub bigger⟩

theorem Intact.later {f : IDs} {A B : Path.Frame} (first : Intact f A) (next : Coarsens A B) :
    Intact f B := by
  intro ne
  obtain ⟨g,mem,sub⟩ := first ne
  exact ((next g mem).sub sub) ne

theorem Coarsens.trans {A B C : Path.Frame} (ab : Coarsens A B) (bc : Coarsens B C) :
    Coarsens A C := fun f h => (ab f h).later bc

theorem Coarsens.refl (A : Path.Frame) : Coarsens A A :=
  fun f hf _ => ⟨f,hf,List.Subset.refl _⟩

theorem old_intact {f : Chunk} {bs : List Bank} (mem : f ∈ files bs) :
    Intact f.xs (cover bs) := fun _ => ⟨f.xs,List.mem_map.mpr ⟨f,mem,rfl⟩,List.Subset.refl _⟩

theorem assembly_whole (r : Chunk) (fs : List Chunk) (bs : List Bank)
    (free : r.mass = 0 → fs = []) :
    Intact r.xs (cover (assemble r fs bs)) ∧
      ∀ f ∈ fs ++ files bs, Intact f.xs (cover (assemble r fs bs)) := by
  by_cases zero : r.mass = 0
  · rw [assemble,if_pos zero,free zero,List.nil_append]
    split
    · next missing => exact ⟨fun ne => False.elim (ne missing),fun _ h => old_intact h⟩
    · refine ⟨?_,?_⟩
      · intro _
        exact ⟨_,List.mem_map.mpr ⟨_,List.mem_cons_self,rfl⟩,fun _ h => List.mem_append_left _ h⟩
      · intro f hf
        exact old_intact (List.mem_cons_of_mem _ (List.mem_append_right _ hf))
  · let q := ranked (fs ++ files (takeIn r.due bs))
    let z := pack q r.mass
    let out : Bank := ⟨r,collect z.1,z.2⟩
    have perm : (z.1 ++ z.2 ++ files (leave r.due bs)).Perm (fs ++ files bs) := by
      have parts : (z.1 ++ z.2).Perm (fs ++ files (takeIn r.due bs)) := by
        unfold z q
        rw [packed_parts]
        exact ranked_perm _
      apply (parts.append_right _).trans
      rw [List.append_assoc]
      exact (adopt_perm r.due bs).append_left _
    rw [assemble,if_neg zero]
    have main : out.main.xs ∈ cover (out::leave r.due bs) :=
      List.mem_map.mpr ⟨_,List.mem_cons_self,rfl⟩
    refine ⟨fun _ => ⟨_,main,fun _ h => List.mem_append_left _ h⟩,?_⟩
    intro f hf
    have pos := perm.mem_iff.mpr hf
    rw [List.append_assoc] at pos
    rcases List.mem_append.mp pos with packed|kept
    · exact fun _ => ⟨_,main,fun _ h => List.mem_append_right _ (contents_mem packed h)⟩
    · exact old_intact (List.mem_cons_of_mem _ kept)

theorem tick {bs : List Bank} (ok : Clean bs) (t : Nat) (p : Nat → Nat) (fresh : IDs) :
    Coarsens (fresh::cover bs) (cover (execute t p fresh bs)) := by
  let a := takeAll t fresh bs
  have empty : (a.root p t).mass = 0 → a.pool = [] := by
    intro free
    change a.weight p + a.carry = 0 at free
    exact no_pool ok t fresh (show a.carry = 0 by omega)
  obtain ⟨core,saved⟩ := assembly_whole (a.root p t) a.pool a.idle empty
  obtain ⟨batch,past⟩ := take_whole t fresh bs
  intro f hf
  rcases List.mem_cons.mp hf with rfl|mem
  · exact core.sub batch
  · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp mem
    rcases past g hg with glued|still
    · exact core.sub glued
    · exact saved g still

#print axioms clean_after
#print axioms no_pool
#print axioms take_whole
#print axioms assembly_whole
#print axioms tick
end Ticket.Machine.Whole

