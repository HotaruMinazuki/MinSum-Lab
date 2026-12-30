import WholeResult

/-! Each fresh nonempty batch provides two tokens. A surviving file
keeps one. A new file with no fresh batch consumes at least two old
tokens, one of which pays for its creation. -/
namespace Ticket.Machine.Whole.Count
open Raw

def batches : List IDs → Nat
  | [] => 0
  | b :: bs => (if b=[] then 0 else 1) + batches bs

def creations (prev : Path.Frame) : List Path.Frame → Nat
  | [] => 0
  | c :: cs => (Path.New prev c).length + creations c cs

def useCount (s : Path.Frame) : Path.Frame → Nat
  | [] => 0
  | g :: gs => (inputs s g).length + useCount s gs

def hits (f : IDs) : Path.Frame → Nat
  | [] => 0
  | g :: gs => (if f≠[] ∧ f ⊆ g then 1 else 0) + hits f gs

theorem zero (B : Path.Frame) : useCount [] B = 0 := by
  induction B with
  | nil => rfl
  | cons g gs ih => simp [useCount,inputs,ih]

theorem addSource (f : IDs) (s B : Path.Frame) :
    useCount (f::s) B = hits f B + useCount s B := by
  induction B with
  | nil => rfl
  | cons g gs ih =>
    rw [useCount,hits,useCount,ih]
    unfold inputs
    rw [List.filter_cons]
    by_cases h : f≠[] ∧ f ⊆ g <;> simp [h] <;> omega

theorem locate {f : IDs} {B : Path.Frame} (pos : 0 < hits f B) :
    ∃ g ∈ B, f ≠ [] ∧ f ⊆ g := by
  induction B with
  | nil => simp [hits] at pos
  | cons g gs ih =>
    by_cases h : f≠[] ∧ f ⊆ g
    · exact ⟨g,List.mem_cons_self,h⟩
    · rw [hits,if_neg h,Nat.zero_add] at pos
      obtain ⟨x,hx,yes⟩ := ih pos
      exact ⟨x,List.mem_cons_of_mem _ hx,yes⟩

theorem hit_once {B : Path.Frame} (nd : B.flatten.Nodup) (f : IDs) :
    hits f B ≤ if f=[] then 0 else 1 := by
  induction B with
  | nil => simp [hits]
  | cons g gs ih =>
    rw [List.flatten_cons] at nd
    obtain ⟨_,tail,sep⟩ := List.pairwise_append.mp nd
    rw [hits]
    by_cases h : f≠[] ∧ f ⊆ g
    · rw [if_pos h,if_neg h.1]
      have z : hits f gs = 0 := by
        apply Nat.eq_zero_of_not_pos
        intro pos
        obtain ⟨k,hk,_,sub⟩ := locate pos
        obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ h.1
        exact sep x (h.2 hx) x (List.mem_flatten.mpr ⟨k,hk,sub hx⟩) rfl
      simp [z]
    · rw [if_neg h,Nat.zero_add]
      exact ih tail

theorem available {B : Path.Frame} (nd : B.flatten.Nodup) (s : Path.Frame) :
    useCount s B ≤ batches s := by
  induction s with
  | nil => simp [zero,batches]
  | cons f fs ih =>
    rw [addSource,batches]
    exact Nat.add_le_add (hit_once nd f) ih

theorem demand {A B : Path.Frame} {b : IDs} (m : Merge A b B)
    (nd : B.flatten.Nodup) {g : IDs} (hg : g ∈ B) :
    1+(if ¬Path.Seen g A then 1 else 0) ≤ (inputs (A++[b,b]) g).length := by
  have reach : Reaches A [b] B := by
    refine ⟨?_,m.files,?_⟩
    · exact fun f hf => m.whole f (List.perm_append_comm.subset hf)
    · rw [List.flatten_cons,List.flatten_nil,List.append_nil]
      exact m.records.trans List.perm_append_comm
  have same := reach.assembled nd hg
  by_cases fresh : b≠[] ∧ b ⊆ g
  · simp only [inputs,List.filter_append,List.filter_cons,decide_eq_true fresh,if_true,
      List.filter_nil,List.length_append,List.length_cons,List.length_nil]
    split <;> omega
  · have old : Path.Same g (inputs A g).flatten := by
      simpa [inputs,List.filter_append,fresh] using same
    have eq : inputs (A++[b,b]) g = inputs A g := by
      simp [inputs,List.filter_append,fresh]
    rw [eq]
    generalize h : inputs A g = t at old ⊢
    cases t with
    | nil =>
      obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (m.files g hg)
      have no := old.1 x hx
      simp at no
    | cons f fs =>
      cases fs with
      | nil =>
        have mem : f ∈ inputs A g := by simp [h]
        have seen : Path.Seen g A := ⟨f,(List.mem_filter.mp mem).1,by simpa using old⟩
        simp [seen]
      | cons k ks =>
        rw [List.length_cons,List.length_cons]
        split <;> omega

theorem required {A B S : Path.Frame}
    (pay : ∀ g ∈ B, 1+(if ¬Path.Seen g A then 1 else 0) ≤ (inputs S g).length) :
    B.length + (Path.New A B).length ≤ useCount S B := by
  induction B with
  | nil => exact Nat.le_refl _
  | cons g gs ih =>
    obtain ⟨u,v⟩ := List.forall_mem_cons.mp pay
    specialize ih v
    rw [useCount,List.length_cons]
    unfold Path.New at ih ⊢
    rw [List.filter_cons]
    split <;> rename_i h <;> simp at h <;> simp [h] at u ih ⊢ <;> omega

theorem append (A B : Path.Frame) : batches (A++B) = batches A + batches B := by
  induction A with
  | nil => simp [batches]
  | cons f fs ih => rw [List.cons_append,batches,batches,ih,Nat.add_assoc]

theorem cap (A : Path.Frame) : batches A ≤ A.length := by
  induction A with
  | nil => exact Nat.le_refl _
  | cons f fs ih => rw [batches,List.length_cons]; split <;> omega

theorem step {A B : Path.Frame} {b : IDs} (m : Merge A b B)
    (nd : B.flatten.Nodup) :
    B.length + (Path.New A B).length ≤ A.length + 2*(if b=[] then 0 else 1) := by
  have req := required (A:=A) (B:=B) (S:=A++[b,b]) (fun _ hg => demand m nd hg)
  have high := Nat.le_trans req (available nd _)
  rw [append,batches,batches,batches] at high
  have less := cap A
  omega

theorem countFrom {A : Path.Frame} {xs : List IDs} {cs : List Path.Frame}
    (r : Runs A xs cs) (nd : ∀ c ∈ cs, c.flatten.Nodup) :
    creations A cs ≤ A.length + 2*batches xs := by
  induction r with
  | nil => simp [creations]
  | cons m _ ih =>
    obtain ⟨first,tail⟩ := List.forall_mem_cons.mp nd
    have s := step m first
    specialize ih tail
    rw [creations,batches]
    omega

theorem count {xs : List IDs} {cs : List Path.Frame} (u : valid xs) (r : Runs [] xs cs) :
    creations [] cs ≤ 2*batches xs := by
  have nd : ∀ c ∈ cs, c.flatten.Nodup := by
    intro c hc
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hc
    exact (r.partition u hi).1
  simpa using countFrom r nd

#print axioms count
end Ticket.Machine.Whole.Count
