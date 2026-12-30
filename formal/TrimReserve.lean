import TrimSolo

/-! Bank both charges. At the end, keep a floor on every version in
reserve instead of charging the algorithm for a loss that never occurred.
During the first nonempty query, hold one extra copy of residual rent. -/
namespace Ticket.Threshold.Changing
open Machine Machine.Raw

def Floor (m : Model) (f : Nat → Nat) :=
  ∀ t, t<m.horizon → ∀ x, m.born x≤t → f x ≤ m.price t x

def liquid (m : Model) (f : Nat → Nat) (t : Nat) (ps : List Pool) :=
  if t<m.horizon then extras ps + reserve m t ps else total f (ids (fs ps))

def extra (b t : Nat) (ps : List Pool) :=
  if t<b then rent t (fs ps) else 0

def bank (m : Model) (f : Nat → Nat) (b t : Nat) (ps : List Pool) :=
  liquid m f t ps + extra b t ps

variable {m : Model} {f : Nat → Nat} {h : Log} {t a b : Nat} {ps : List Pool} {xs : IDs}

theorem kept (low : Floor m f) (ok : OK m h t ps) (stop : t<m.horizon)
    (past : Here m t ps) (nd : (ids (fs ps)).Nodup) :
    liquid m f (t+1) (cut (m.price (t+1)) ps) ≤ extras ps + reserve m t ps := by
  rw [liquid]
  split
  · rename_i next
    have le := down ok next past nd
    simpa only [reserve,ids_cut] using le
  · rw [ids_cut]
    exact Nat.le_trans (total_mono (fun x hx => low t stop x (past x hx))) (Nat.le_add_left _ _)

def tight (m : Model) (f : Nat → Nat) (a b t : Nat) (ps : List Pool) (xs : IDs)
    (z : Out) :=
  let next := cut (m.price (t+1)) z.pools
  let after := bank m f b (t+1) next
  let before := bank m f b t ps
  let bill := Path.charge m 1 t (output (fs ps)) (output (fs z.pools))
  let inCost := total (m.price t) xs
  (t+1 < b → Solo next) ∧
  bill + after + rent (t+1) (fs next) + Saving.reserve a b t ≤
    before + rent t (fs ps) + 3*z.marks.length + inCost + Saving.reserve a b (t+1) ∧
  bill + after + Saving.reserve a b t ≤
    before + 2*z.marks.length + inCost + (fs z.pools).length + Saving.reserve a b (t+1)

theorem write_actual (st : Inv m t h ps) (input : Arrival m t xs)
    (stop : t<m.horizon) (alive : xs ≠ [] → 0 < total (m.price t) xs)
    (nd : (xs++ids (fs ps)).Nodup) :
    Writes m t ps (execute (m.price t) t xs ps) := by
  have first := accept_ok st.past input stop st.fit nd alive
  exact (write_accept st.past input stop st.fit nd alive).then
    (write_wake first.fit stop (first.unique nd))

theorem tight_step (w : Window m a b) (low : Floor m f)
    (st : Inv m t h ps) (input : Arrival m t xs)
    (stop : t<m.horizon) (pos : Positive m) (solo : t<b → Solo ps) :
    tight m f a b t ps xs (execute (m.price t) t xs ps) := by
  have nd : (xs++ids (fs ps)).Nodup := by
    apply contents_unique
    intro x
    rw [st.counted input x]
    split <;> omega
  have alive : xs ≠ [] → 0 < total (m.price t) xs := by
    intro nonempty
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ nonempty
    exact Nat.lt_of_lt_of_le (pos t stop x (Nat.le_of_eq (input.here hx))) (total_mem _ hx)
  let z := execute (m.price t) t xs ps
  have all : Action m h t xs ps z ∧ After t z.pools := after_action st input stop pos
  obtain ⟨step,late⟩ := all
  have past : Here m t z.pools := by
    intro x hx
    have present := tagged hx
    rw [step.inventory.count_eq,st.counted input x] at present
    split at present <;> omega
  have money := kept low step.fit stop past (step.unique nd)
  have price : reserve m t z.pools = total (m.price t) xs + reserve m t ps := by
    rw [reserve,total_perm _ step.inventory,total_join,reserve]
  have clock := elapsed step.fit late
  unfold phi at clock
  have start : liquid m f t ps = extras ps + reserve m t ps := if_pos stop
  change tight m f a b t ps xs z
  simp only [tight,bank,start,extra,rent_cut,Saving.reserve]
  by_cases early : t<b
  · obtain ⟨shape,empty⟩ := early_shape w st input early
    have small : Solo z.pools ∧ rent t (fs z.pools) ≤ rent t (fs ps) + z.marks.length ∧
        Path.charge m 1 t (output (fs ps)) (output (fs z.pools)) ≤
          total (m.price t) xs + (fs z.pools).length :=
      solo_step st.fit (solo early) shape alive
    have fee := no_extra small.1
    have issue : total (m.price t) xs ≤ z.marks.length := issued_batch _ _ _ _
    have gain : b-max a t ≤ b-max a (t+1) + (fs z.pools).length := by
      by_cases before : t<a
      · omega
      obtain ⟨x,hx⟩ := w.first
      have correct : Path.FrameOK m 1 t (output (fs z.pools)) := (change st input stop pos).legal
      obtain ⟨g,hg,_⟩ := correct.2.2 x (by omega)
      have atLeast := List.length_pos_of_mem hg
      rw [output,List.length_map] at atLeast
      omega
    refine ⟨?_,?_⟩
    · intro next
      by_cases before : t<a
      · have no : z.pools = [] := by
          obtain ⟨e1,e2⟩ := empty before
          rw [show z = execute (m.price t) t xs ps by rfl,e1,e2,
            Dilate.idle _ (by simp [Dilate.Quiet])]
        rw [no]
        exact Or.inl rfl
      rw [w.flat _ (Nat.le_of_not_gt before) next,cut_stable step.fit]
      exact small.1
    · rw [if_pos early]
      obtain ⟨_,rents,charge⟩ := small
      split <;> omega
  · have material : Writes m t ps z := write_actual st input stop alive nd
    have build := material.actual
    have actual := step.actual
    simp only [output,List.length_map,phi] at build actual ⊢
    rw [if_neg early,if_neg (show ¬t+1<b by omega)]
    exact ⟨fun _ => by omega,by omega,by omega⟩

#print axioms kept
#print axioms tight_step
end Ticket.Threshold.Changing
