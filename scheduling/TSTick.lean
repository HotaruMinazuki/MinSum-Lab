import TSWake

namespace Ticket.Threshold
open Machine

def execute (w : Nat → Nat) (t : Nat) (xs : IDs) (ps : List Pool) :=
  let z := accept w t xs ps
  combine z (wake t z.pools)

structure Inv (m : Model) (t : Nat) (h : Log) (ps : List Pool) : Prop where
  fit : OK m h t ps
  partition : ∀ x, (ids (fs ps)).count x = if m.born x < t then 1 else 0
  past : older m t h

variable {m : Model} {t : Nat} {h : Log} {ps : List Pool} {xs : IDs}

theorem Inv.start (m : Model) : Inv m 0 [] [] := by
  constructor <;> simp [OK,older]

theorem Inv.counted (st : Inv m t h ps) (input : Arrival m t xs) (x : Nat) :
    (xs++ids (fs ps)).count x = if m.born x < t+1 then 1 else 0 := by
  rw [List.count_append,input x,st.partition x]
  split <;> split <;> split <;> omega

theorem ids_mem {f : Box} {boxes : List Box} {x : Nat}
    (mem : f ∈ boxes) (has : x ∈ f.ids) : x ∈ ids boxes :=
  List.mem_flatMap.mpr ⟨f,mem,has⟩

/- The one-frame argument is the box version of Machine.one_frame. -/
theorem one_output {fs : List Box}
    (real : ∀ f ∈ fs, f.ids ≠ []) (nd : ∀ x, (ids fs).count x ≤ 1) :
    Path.Unique (fs.map Box.ids) ∧ ∀ f ∈ fs, f.ids.Nodup := by
  induction fs with
  | nil => simp [Path.Unique]
  | cons f fs ih =>
    obtain ⟨nonempty,more⟩ := List.forall_mem_cons.mp real
    have disjoint (x : Nat) : f.ids.count x + (ids fs).count x ≤ 1 := by
      simpa only [ids_cons,List.count_append] using nd x
    have tail : ∀ x, (ids fs).count x ≤ 1 := fun x => by
      have bound := disjoint x
      omega
    obtain ⟨unique,rest⟩ := ih more tail
    constructor
    · unfold Path.Unique
      rw [List.map_cons,List.pairwise_cons]
      refine ⟨?_,unique⟩
      intro ys mem same
      obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ nonempty
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp mem
      have a := tagged hx
      have b := tagged (ids_mem hg (same.1 x hx))
      have e := disjoint x
      omega
    · rw [List.forall_mem_cons]
      refine ⟨contents_unique ?_,rest⟩
      intro x
      have lim := disjoint x
      omega


theorem Inv.frame (st : Inv m (t+1) h ps) :
    Path.FrameOK m 1 t (output (fs ps)) := by
  have nd : ∀ x, (ids (fs ps)).count x ≤ 1 := by
    intro x
    rw [st.partition x]
    split <;> omega
  have real : ∀ f ∈ fs ps, f.ids ≠ [] := by
    intro f hf
    obtain ⟨_,_,_,ok⟩ := st.fit.boxes f hf
    exact ok.not_empty
  obtain ⟨one,distinct⟩ := one_output real nd
  refine ⟨one,?_,?_⟩
  · intro ys hy
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hy
    refine ⟨distinct f hf,?_⟩
    intro x hx
    have present := tagged (ids_mem hf hx)
    rw [st.partition x] at present
    split at present <;> omega
  · intro x old
    have present : x ∈ ids (fs ps) := by
      rw [← List.count_pos_iff,st.partition x]
      split <;> omega
    obtain ⟨f,hf,hx⟩ := List.mem_flatMap.mp present
    exact ⟨f.ids,List.mem_map.mpr ⟨f,hf,rfl⟩,hx⟩

structure Transition (m : Model) (t : Nat) (h : Log) (ps : List Pool) (xs : IDs)
    (z : Out) : Prop where
  next : Inv m (t+1) (h++z.marks) z.pools
  silence : xs=[] → (output (fs z.pools)).length ≤ (output (fs ps)).length
  issued : More m h z.marks
  bill : Path.charge m 1 t (output (fs ps)) (output (fs z.pools)) + phi (t+1) z.pools ≤
    phi t ps + 3*z.marks.length

theorem transition (st : Inv m t h ps) (input : Arrival m t xs)
    (stop : t<m.horizon) (fixed : Static m)
    (pos : xs≠[] → 0<total (m.price t) xs) :
    Transition m t h ps xs (execute (m.price t) t xs ps) := by
  have nd : (xs++ids (fs ps)).Nodup := by
    apply contents_unique
    intro x
    rw [st.counted input x]
    split <;> omega
  have first := accept_ok st.past input stop st.fit nd pos
  obtain ⟨second,later⟩ := wake_ok first.fit stop (first.unique nd)
  let z := execute (m.price t) t xs ps
  have step : Action m h t xs ps z := first.then second
  obtain ⟨ok,paid⟩ := step.fit.tick fixed later
  refine ⟨⟨ok,?_,?_⟩,?_,step.issued,?_⟩
  · intro x
    exact (step.inventory.count_eq x).trans (st.counted input x)
  · intro a ha
    rcases List.mem_append.mp ha with old|new
    · obtain ⟨age,time⟩ := st.past a old
      exact ⟨age,by omega⟩
    · exact ⟨(step.issued.valid.1 a new).1,by rw [step.time a new]; omega⟩
  · intro no
    change (output (fs z.pools)).length ≤ _
    simpa [output,no] using step.count
  · change Path.charge m 1 t (output (fs ps)) (output (fs z.pools)) + phi (t+1) z.pools ≤
      phi t ps + 3*z.marks.length
    have bill := step.actual
    omega

#print axioms Inv.frame
#print axioms transition
end Ticket.Threshold
