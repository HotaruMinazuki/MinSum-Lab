import Meld

namespace Ticket.Machine.Leftist
open Heap

/-- Expose a logical order for proofs. Updates drain only a fully released heap. -/
def drain : Heap → List Chunk
  | empty => []
  | node _ x l r => x.file :: drain (meld l r)
termination_by h => size h
decreasing_by exact pop_small _ _ _ _

theorem drain_perm (h : Heap) : (drain h).Perm (all h) := by
  induction h using drain.induct with
  | case1 => rw [drain,all]
  | case2 i x l r ih =>
    rw [drain,all]
    exact List.Perm.cons _ (ih.trans (meld_perm _ _))

theorem drain_sorted {h : Heap} (ok : Valid h) : (drain h).Pairwise LE := by
  induction h using drain.induct with
  | case1 => rw [drain]; exact .nil
  | case2 i x l r ih =>
    rw [drain]
    refine List.pairwise_cons.mpr ⟨?_,ih (meld_ok ok.1 ok.2.1)⟩
    intro f hf
    exact ok.2.2.2.2 f (((drain_perm _).trans (meld_perm _ _)).mem_iff.mp hf)

def first (d : Nat) : Heap → Nat
  | empty => d
  | node _ x _ _ => min d x.file.due

theorem first_eq {h : Heap} (ok : Valid h) (d : Nat) :
    first d h = Jump.earliest d (drain h) := by
  cases h with
  | empty => rw [first,drain,Jump.earliest]
  | node i x l r =>
    have firstLower := drain_sorted ok
    rw [drain] at firstLower
    have low := (List.pairwise_cons.mp firstLower).1
    have lower : min d x.file.due ≤ Jump.earliest d (drain (meld l r)) := by
      apply Jump.earliest_after (Nat.min_le_left _ _)
      intro f hf
      have le := low f hf
      simp only [LE,key,decide_eq_true_eq] at le
      omega
    have upper := Jump.earliest_le d (drain (meld l r))
    rw [first,drain,Jump.earliest]
    omega

theorem low_member {f : Chunk} (nonempty : f.xs ≠ []) : lowID f ∈ f.xs := by
  have fold (xs : IDs) (a : Nat) : xs.foldl min a = a ∨ xs.foldl min a ∈ xs := by
    induction xs generalizing a with
    | nil => exact Or.inl rfl
    | cons x xs ih =>
      rw [List.foldl_cons]
      rcases ih (min a x) with e|mem
      · rw [e]
        by_cases hi : a ≤ x
        · exact Or.inl (Nat.min_eq_left hi)
        · exact Or.inr (by rw [Nat.min_eq_right (by omega)]; exact List.mem_cons_self)
      · exact Or.inr (List.mem_cons_of_mem _ mem)
  rw [lowID]
  rcases fold f.xs (f.xs.headD 0) with h|h
  · rw [h]
    cases eq : f.xs with
    | nil => contradiction
    | cons x xs => exact List.mem_cons_self
  · exact h

theorem distinct {fs : List Chunk} (nd : (contents fs).Nodup)
    (real : ∀ f ∈ fs, f.xs ≠ []) : (fs.map lowID).Nodup := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
    rw [contents_cons] at nd
    obtain ⟨_,tail,separate⟩ := List.pairwise_append.mp nd
    obtain ⟨valid,other⟩ := List.forall_mem_cons.mp real
    rw [List.map_cons]
    apply List.nodup_cons.mpr
    refine ⟨?_,ih tail other⟩
    intro bad
    obtain ⟨g,hg,eq⟩ := List.mem_map.mp bad
    exact separate _ (low_member valid) _ (contents_mem hg (low_member (other g hg))) eq.symm

theorem ordered_unique {xs ys : List Chunk}
    (perm : xs.Perm ys) (a : xs.Pairwise LE) (b : ys.Pairwise LE)
    (unique : (xs.map lowID).Nodup) : xs = ys := by
  induction xs generalizing ys with
  | nil => exact (List.Perm.eq_nil perm.symm).symm
  | cons x xs ih =>
    cases ys with
    | nil => have h := perm.length_eq; simp at h
    | cons y ys =>
      obtain ⟨lx,sx⟩ := List.pairwise_cons.mp a
      obtain ⟨ly,sy⟩ := List.pairwise_cons.mp b
      rw [List.map_cons] at unique
      obtain ⟨absent,tail⟩ := List.nodup_cons.mp unique
      by_cases same : x = y
      · subst y
        exact congrArg (List.cons x) (ih (List.Perm.cons_inv perm) sx sy tail)
      · have yy := (List.mem_cons.mp (perm.mem_iff.mpr List.mem_cons_self)).resolve_left
          (Ne.symm same)
        have xx := (List.mem_cons.mp (perm.mem_iff.mp List.mem_cons_self)).resolve_left same
        have left := lx y yy
        have right := ly x xx
        simp only [LE,key,decide_eq_true_eq] at left right
        exact False.elim (absent (List.mem_map.mpr ⟨y,yy,by omega⟩))

theorem drain_ranked {h : Heap} {fs : List Chunk} (ok : Valid h)
    (items : (all h).Perm fs) (keys : (fs.map lowID).Nodup) : drain h = ranked fs := by
  have perm := (drain_perm h).trans items
  apply ordered_unique (perm.trans (ranked_perm _).symm) (drain_sorted ok)
  · exact List.sorted_mergeSort (le:=key)
      (by intro a b c; simp only [key,decide_eq_true_eq]; omega)
      (by intro a b; simp [key]; omega) fs
  · exact (perm.map lowID).nodup_iff.mpr keys

def insert (f : Chunk) (h : Heap) := meld (node 1 (item f) empty empty) h

theorem insert_ok (f : Chunk) {h : Heap} (ok : Valid h) : Valid (insert f h) := by
  apply meld_ok _ ok
  simp [Valid,rank,all]

theorem insert_perm (f : Chunk) (h : Heap) : (all (insert f h)).Perm (f::all h) :=
  meld_perm _ _

def collectDue (t : Nat) : Heap → List Chunk × Heap
  | empty => ([],empty)
  | node i x l r =>
    if x.file.due ≤ t then
      let rest := collectDue t (meld l r)
      (x.file :: rest.1,rest.2)
    else ([],node i x l r)
termination_by h => size h
decreasing_by exact pop_small _ _ _ _

def consume : Heap → Nat → List Chunk × Heap
  | empty,_ => ([],empty)
  | node i x l r,budget =>
    if x.file.mass < budget then
      let rest := consume (meld l r) (budget-x.file.mass)
      (x.file::rest.1,rest.2)
    else ([],node i x l r)
termination_by h _ => size h
decreasing_by exact pop_small _ _ _ _

theorem consume_eq {h : Heap} (ok : Valid h) (n : Nat) :
    Valid (consume h n).2 ∧
    pack (drain h) n = ((consume h n).1,drain (consume h n).2) := by
  induction h using drain.induct generalizing n with
  | case1 => simp [drain,consume,Valid,pack]
  | case2 i x l r ih =>
    rw [drain,pack,consume]
    by_cases fits : x.file.mass < n
    · obtain ⟨valid,part⟩ := ih (meld_ok ok.1 ok.2.1) (n-x.file.mass)
      simp only [if_pos fits,part]
      exact ⟨valid,trivial⟩
    · simp only [if_neg fits,drain,ok,true_and]

theorem due_eq (t : Nat) {h : Heap} (ok : Valid h) :
    Valid (collectDue t h).2 ∧
      (collectDue t h).1 = mature t (drain h) ∧
      drain (collectDue t h).2 = later t (drain h) := by
  induction h using drain.induct with
  | case1 => rw [drain,collectDue,drain]; exact ⟨True.intro,rfl,rfl⟩
  | case2 i x l r ih =>
    rw [collectDue]
    by_cases hit : x.file.due ≤ t
    · obtain ⟨valid,early,rest⟩ := ih (meld_ok ok.1 ok.2.1)
      rw [if_pos hit]
      refine ⟨valid,?_,?_⟩
      · simp [drain,early,mature,ripe,hit]
      · simp [drain,rest,later,ripe,hit]
    · have allLate : ∀ f ∈ drain (node i x l r), t < f.due := by
        have sorted := drain_sorted ok
        rw [drain] at sorted ⊢
        intro f hf
        rcases List.mem_cons.mp hf with rfl|mem
        · omega
        · have keyLe := (List.pairwise_cons.mp sorted).1 f mem
          simp only [LE,key,decide_eq_true_eq] at keyLe
          omega
      rw [if_neg hit]
      refine ⟨ok,?_,?_⟩
      · symm
        apply List.filter_eq_nil_iff.mpr
        intro f hf
        simp [ripe,Nat.not_le_of_gt (allLate f hf)]
      · symm
        apply List.filter_eq_self.mpr
        intro f hf
        simp [ripe,Nat.not_le_of_gt (allLate f hf)]

#print axioms drain_ranked
#print axioms first_eq
#print axioms consume_eq
#print axioms due_eq
end Ticket.Machine.Leftist

