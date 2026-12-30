import WholePath

/-! Whole-file conservation between arbitrary output times. For a frame
at step i (zero-based), take the old files and all batches strictly after
i through j. They form a disjoint partition of the files at step j, with
empty batches ignored. -/
namespace Ticket.Machine.Whole

structure Reaches (before : Path.Frame) (batches : List IDs) (after : Path.Frame) : Prop where
  whole : Coarsens (before ++ batches) after
  files : ∀ g ∈ after, g ≠ []
  labels : after.flatten.Perm (before.flatten ++ batches.flatten)

theorem Reaches.beforeStep {A B C : Path.Frame} {xs : List IDs} {fresh : IDs}
    (z : Reaches B xs C) (first : Merge A fresh B) : Reaches A (fresh::xs) C := by
  have old : Coarsens B C := fun f hf => z.whole f (List.mem_append_left _ hf)
  refine ⟨?_,z.files,?_⟩
  · intro f hf
    rcases List.mem_append.mp hf with early|new
    · exact (first.old f early).later old
    · rcases List.mem_cons.mp new with rfl|later
      · exact first.batch.later old
      · exact z.whole f (List.mem_append_right _ later)
  · rw [List.flatten_cons,← List.append_assoc]
    exact z.labels.trans ((first.records.trans List.perm_append_comm).append_right _)

theorem Runs.length {A : Path.Frame} {xs : List IDs} {fs : List Path.Frame}
    (z : Runs A xs fs) : fs.length = xs.length := by
  induction z with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem Runs.until {A : Path.Frame} {xs : List IDs} {fs : List Path.Frame} (z : Runs A xs fs)
    {i : Nat} (hi : i < fs.length) : Reaches A (xs.take (i+1)) fs[i] := by
  induction z generalizing i with
  | nil => contradiction
  | @cons prev now fresh xs fs first tail ih =>
    cases i with
    | zero =>
      rw [List.getElem_cons_zero,List.take_succ_cons,List.take_zero]
      refine ⟨?_,first.files,?_⟩
      · intro f hf
        exact first.whole f (List.perm_append_comm.subset hf)
      · rw [List.flatten_cons,List.flatten_nil,List.append_nil]
        exact first.records.trans List.perm_append_comm
    | succ i =>
      rw [List.getElem_cons_succ,List.take_succ_cons]
      exact (ih (Nat.lt_of_succ_lt_succ hi)).beforeStep first

theorem Runs.suffix {A : Path.Frame} {xs : List IDs} {fs : List Path.Frame} (z : Runs A xs fs)
    {i : Nat} (hi : i < fs.length) : Runs fs[i] (xs.drop (i+1)) (fs.drop (i+1)) := by
  induction z generalizing i with
  | nil => contradiction
  | cons first tail ih =>
    cases i with
    | zero => exact tail
    | succ i =>
      rw [List.getElem_cons_succ,List.drop_succ_cons,List.drop_succ_cons]
      exact ih (Nat.lt_of_succ_lt_succ hi)

def between (xs : List IDs) (i j : Nat) := (xs.drop (i+1)).take (j-i)

theorem Runs.across {A : Path.Frame} {xs : List IDs} {fs : List Path.Frame} (z : Runs A xs fs)
    {i j : Nat} (le : i ≤ j) (hj : j < fs.length) :
    Reaches (fs[i]'(by omega)) (between xs i j) fs[j] := by
  by_cases eq : i = j
  · subst i
    have real := (z.until hj).files
    simp only [between,Nat.sub_self,List.take_zero,List.append_nil]
    refine ⟨?_,real,?_⟩
    · rw [List.append_nil]; exact Coarsens.refl _
    · rw [List.flatten_nil,List.append_nil]
  · have inside : j-i-1 < (fs.drop (i+1)).length := by rw [List.length_drop]; omega
    have cut := (z.suffix (i:=i) (by omega)).until inside
    simp only [List.getElem_drop,show i+1+(j-i-1)=j by omega,show j-i-1+1=j-i by omega] at cut
    exact cut

theorem Runs.partition {xs : List IDs} {fs : List Path.Frame} (z : Runs [] xs fs)
    (u : Raw.valid xs) {i : Nat} (hi : i < fs.length) :
    fs[i].flatten.Nodup ∧ (∀ f ∈ fs[i], f ≠ []) ∧ fs[i].flatten.Perm (Raw.arrived xs i) := by
  have h := z.until hi
  have labels : fs[i].flatten.Perm (Raw.arrived xs i) := h.labels
  have parts := congrArg List.flatten (List.take_append_drop (i+1) xs)
  rw [List.flatten_append] at parts
  have nd : (Raw.arrived xs i ++ (xs.drop (i+1)).flatten).Nodup := parts.symm ▸ u
  exact ⟨labels.symm.nodup (List.pairwise_append.mp nd).1,h.files,labels⟩

theorem intersect {A : Path.Frame} {g h : IDs} {x : Nat} (nd : A.flatten.Nodup)
    (hg : g ∈ A) (hh : h ∈ A) (xg : x ∈ g) (xh : x ∈ h) : g = h := by
  induction A with
  | nil => contradiction
  | cons f fs ih =>
    rw [List.flatten_cons] at nd
    obtain ⟨_,tail,sep⟩ := List.pairwise_append.mp nd
    rcases List.mem_cons.mp hg with rfl|left
    · rcases List.mem_cons.mp hh with rfl|right
      · rfl
      · exact False.elim (sep x xg x (List.mem_flatten.mpr ⟨_,right,xh⟩) rfl)
    · rcases List.mem_cons.mp hh with rfl|right
      · exact False.elim (sep x xh x (List.mem_flatten.mpr ⟨_,left,xg⟩) rfl)
      · exact ih tail left right

def Destination (f : IDs) (B : Path.Frame) (g : IDs) :=
  g ∈ B ∧ f ⊆ g ∧ ∀ h ∈ B, ∀ x ∈ f, x ∈ h → h = g

theorem destination {f : IDs} {B : Path.Frame} (nd : B.flatten.Nodup)
    (ne : f ≠ []) (toB : Intact f B) : ∃ g, Destination f B g := by
  obtain ⟨g,hg,sub⟩ := toB ne
  exact ⟨g,hg,sub,fun h hh x hx mem => intersect nd hh hg mem (sub hx)⟩

theorem Reaches.old {A B : Path.Frame} {xs : List IDs} (z : Reaches A xs B)
    (nd : B.flatten.Nodup) {f : IDs} (hf : f ∈ A) (ne : f ≠ []) :
    ∃ g, Destination f B g ∧ (Path.Same f g ∨ g ∈ Path.New A B) := by
  obtain ⟨g,target⟩ := destination nd ne (z.whole f (List.mem_append_left _ hf))
  refine ⟨g,target,?_⟩
  by_cases seen : Path.Seen g A
  · obtain ⟨h,hh,same⟩ := seen
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ ne
    have before := (List.pairwise_append.mp (z.labels.nodup nd)).1
    have eq := intersect before hf hh hx (same.1 x (target.2.1 hx))
    subst h
    exact Or.inl same.symm
  · exact Or.inr (Path.mem_new.mpr ⟨target.1,seen⟩)

theorem Reaches.fresh {A B : Path.Frame} {xs : List IDs} (z : Reaches A xs B)
    (nd : B.flatten.Nodup) {f : IDs} (hf : f ∈ xs) (ne : f ≠ []) :
    ∃ g, Destination f B g ∧ g ∈ Path.New A B := by
  obtain ⟨g,target⟩ := destination nd ne (z.whole f (List.mem_append_right _ hf))
  refine ⟨g,target,Path.mem_new.mpr ⟨target.1,?_⟩⟩
  rintro ⟨h,hh,same⟩
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ ne
  have sep := (List.pairwise_append.mp (z.labels.nodup nd)).2.2
  exact sep x (List.mem_flatten.mpr ⟨h,hh,same.1 x (target.2.1 hx)⟩)
    x (List.mem_flatten.mpr ⟨_,hf,hx⟩) rfl

def inputs (source : Path.Frame) (g : IDs) :=
  source.filter (fun f => decide (f ≠ [] ∧ f ⊆ g))

theorem Reaches.assembled {A B : Path.Frame} {xs : List IDs} (z : Reaches A xs B)
    (nd : B.flatten.Nodup) {g : IDs} (hg : g ∈ B) :
    Path.Same g (inputs (A ++ xs) g).flatten := by
  constructor
  · intro x hx
    have mem : x ∈ (A ++ xs).flatten := by
      rw [List.flatten_append]
      exact z.labels.subset (List.mem_flatten.mpr ⟨_,hg,hx⟩)
    obtain ⟨f,hf,xf⟩ := List.mem_flatten.mp mem
    have ne : f ≠ [] := by intro eq; simp [eq] at xf
    obtain ⟨k,hk,sub⟩ := z.whole f hf ne
    have same := intersect nd hk hg (sub xf) hx
    subst k
    exact List.mem_flatten.mpr ⟨f,List.mem_filter.mpr ⟨hf,decide_eq_true ⟨ne,sub⟩⟩,xf⟩
  · intro x hx
    obtain ⟨f,hf,xf⟩ := List.mem_flatten.mp hx
    exact (of_decide_eq_true (List.mem_filter.mp hf).2).2 xf

#print axioms Runs.until
#print axioms Runs.across
#print axioms Runs.partition
#print axioms Reaches.old
#print axioms Reaches.fresh
#print axioms Reaches.assembled
end Ticket.Machine.Whole

