import TrimTick

namespace Ticket.Threshold.Changing
open Machine Machine.Raw

variable {m : Model} {h : Log} {xs : IDs} {t : Nat} {ps : List Pool}

theorem fresh_frame (fit : OK m h t ps)
    (inv : ∀ x, (ids (fs ps)).count x = if m.born x < t+1 then 1 else 0) :
    Path.FrameOK m 1 t (output (fs ps)) := by
  have nd : ∀ x, (ids (fs ps)).count x ≤ 1 := by
    intro x
    rw [inv x]
    split <;> omega
  have real : ∀ f ∈ fs ps, f.ids ≠ [] := by
    intro f hf
    obtain ⟨_,_,_,ok⟩ := fit.boxes f hf
    exact ok.not_empty
  obtain ⟨one,distinct⟩ := one_output real nd
  refine ⟨one,?_,?_⟩
  · intro ys hy
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hy
    refine ⟨distinct f hf,?_⟩
    intro x hx
    have present := tagged (ids_mem hf hx)
    rw [inv x] at present
    split at present <;> omega
  · intro x old
    have present : x ∈ ids (fs ps) := by
      rw [← List.count_pos_iff,inv x]
      split <;> omega
    obtain ⟨f,hf,hx⟩ := List.mem_flatMap.mp present
    exact ⟨f.ids,List.mem_map.mpr ⟨f,hf,rfl⟩,hx⟩

def funds (m : Model) (t : Nat) (ps : List Pool) :=
  if t < m.horizon then phi t ps + reserve m t ps else 0

structure Result (m : Model) (t : Nat) (h : Log) (ps : List Pool) (xs : IDs)
    (z : Out) : Prop where
  next : t+1 < m.horizon → Inv m (t+1) (h++z.marks) (cut (m.price (t+1)) z.pools)
  legal : Path.FrameOK m 1 t (output (fs z.pools))
  silence : xs=[] → (output (fs z.pools)).length ≤ (output (fs ps)).length
  issued : More m h z.marks
  initial : total (m.price t) xs ≤ z.marks.length
  bill : Path.charge m 1 t (output (fs ps)) (output (fs z.pools)) +
    funds m (t+1) (cut (m.price (t+1)) z.pools) ≤
    funds m t ps + 3*z.marks.length + total (m.price t) xs

theorem issued_batch (w : Nat → Nat) (t : Nat) (ps : List Pool) (xs : IDs) :
    total w xs ≤ (execute w t xs ps).marks.length := by
  by_cases void : xs=[]
  · simp [void]
  · simp only [execute,accept,if_neg void,combine,addMarks,bornBox,freshTags,
      List.length_append,mint_size,List.length_map,schedule_length]
    omega

theorem change (st : Inv m t h ps) (input : Arrival m t xs)
    (stop : t<m.horizon) (pos : Positive m) :
    Result m t h ps xs (execute (m.price t) t xs ps) := by
  have nd : (xs++ids (fs ps)).Nodup := by
    apply contents_unique
    intro x
    rw [st.counted input x]
    split <;> omega
  have alive : xs ≠ [] → 0 < total (m.price t) xs := by
    intro nonempty
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ nonempty
    exact Nat.lt_of_lt_of_le (pos t stop x (Nat.le_of_eq (input.here hx))) (total_mem _ hx)
  have first := accept_ok st.past input stop st.fit nd alive
  obtain ⟨second,later⟩ := wake_ok first.fit stop (first.unique nd)
  let z := execute (m.price t) t xs ps
  have step : Action m h t xs ps z := first.then second
  have wait : After t z.pools := later
  have inv : ∀ x, (ids (fs z.pools)).count x = if m.born x < t+1 then 1 else 0 :=
    fun x => (step.inventory.count_eq x).trans (st.counted input x)
  have past : Here m t z.pools := by
    intro x hx
    have present := tagged hx
    rw [inv x] at present
    split at present <;> omega
  change Result m t h ps xs z
  refine ⟨?_,fresh_frame step.fit inv,?_,step.issued,issued_batch _ _ _ _,?_⟩
  · intro next
    refine ⟨revise_ok step.fit next past (step.unique nd) wait pos,?_,?_⟩
    · intro x
      rw [ids_cut,inv]
    · intro a ha
      rcases List.mem_append.mp ha with old|new
      · obtain ⟨age,time⟩ := st.past a old
        exact ⟨age,by omega⟩
      · exact ⟨(step.issued.valid.1 a new).1,by rw [step.time a new]; omega⟩
  · intro no
    simpa [output,no] using step.count
  · have pay := step.actual
    have clock := elapsed step.fit wait
    have value : reserve m t z.pools = total (m.price t) xs + reserve m t ps := by
      rw [reserve,total_perm _ step.inventory,total_join,reserve]
    rw [funds,funds,if_pos stop]
    split
    · rename_i next
      have kept := down step.fit next past (step.unique nd)
      simp only [phi,rent_cut,reserve,ids_cut] at pay clock value kept ⊢
      omega
    · omega

#print axioms fresh_frame
#print axioms issued_batch
#print axioms change

end Ticket.Threshold.Changing
