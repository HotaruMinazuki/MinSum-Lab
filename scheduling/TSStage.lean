import TSArchive

namespace Ticket.Threshold
open Machine

def entering (w : Nat → Nat) (xs : IDs) := if total w xs=0 then [] else xs

def deferred (w : Nat → Nat) (xs old : IDs) := if total w xs=0 then xs++old else old

structure Stage (m : Model) (t : Nat) (h : Log) (s : Store) (xs zs : IDs) (z : Out) : Prop where
  safe : Safe m h t z
  later : After t z.pools
  funded : z.marks ≠ [] → Funded t (s.bank t) z
  free : total (m.price t) zs=0
  witness : Witness m t h zs
  inventory : ∀ x, (zs++ids (fs z.pools)).count x=if m.born x < t+1 then 1 else 0
  quiet : xs=[] → (fs z.pools).length ≤ (fs s.pools).length ∧ zs=s.pending
  funds : bill (m.price t) s.frame (fs z.pools) + phi t z.pools ≤ s.bank t+3*z.marks.length

variable {m : Model} {t : Nat} {h : Log} {s : Store} {xs zs : IDs} {z : Out}

theorem Stage.nd (ok : Stage m t h s xs zs z) : (ids (fs z.pools)).Nodup := by
  apply contents_unique
  intro x
  have count := ok.inventory x
  rw [List.count_append] at count
  split at count <;> omega

theorem prepare (st : Stable m t h s) (input : Arrival m t xs) (stop : t<m.horizon) :
    Stage m t h s xs (deferred (m.price t) xs s.pending)
      (execute (m.price t) t (entering (m.price t) xs) s.pools) := by
  let ys := entering (m.price t) xs
  let zs := deferred (m.price t) xs s.pending
  let z := execute (m.price t) t ys s.pools
  have all (x : Nat) : (zs++(ys++ids (fs s.pools))).count x =
      if m.born x<t+1 then 1 else 0 := by
    rw [← st.counted input x,Store.all]
    unfold zs ys entering deferred
    split <;> simp only [List.count_append,List.count_nil] <;> omega
  have nd : (ys++ids (fs s.pools)).Nodup := by
    apply contents_unique
    intro x
    have eq := all x
    rw [List.count_append] at eq
    split at eq <;> omega
  have act : Action m h t ys s.pools z ∧ After t z.pools ∧
      (z.marks ≠ [] → Funded t (s.bank t) z) := by
    by_cases zero : total (m.price t) xs=0
    · have eq : ys=[] := if_pos zero
      have wakeEq : z=wake t s.pools := by
        simp [z,eq,execute,accept,combine,addMarks]
      rw [eq,wakeEq]
      rw [eq,List.nil_append] at nd
      obtain ⟨done,late⟩ := wake_ok st.fit stop nd
      refine ⟨done,late,?_⟩
      intro marked
      apply paid_wake st.fit stop nd
      intro empty
      rw [empty] at marked
      exact marked rfl
    · have eq : ys=xs := if_neg zero
      have pos : ys ≠ [] → 0<total (m.price t) ys := by rw [eq]; omega
      have batch : Arrival m t ys := eq.symm ▸ input
      have first := accept_ok st.past batch stop st.fit nd pos
      obtain ⟨second,later⟩ := wake_ok first.fit stop (first.unique nd)
      exact ⟨first.then second,later,paid_execute st.past batch stop st.fit nd pos⟩
  obtain ⟨action,after,paid⟩ := act
  change Stage m t h s xs zs z
  refine ⟨action.toSafe,after,paid,?_,?_,?_,?_,action.actual_bill s.active⟩
  · unfold zs deferred
    split
    · rw [total_join,st.free]
      omega
    · exact st.free
  · unfold zs deferred
    split
    · cases xs with
      | nil => exact st.good
      | cons x more =>
        intro y rest eq
        obtain ⟨rfl,_⟩ := List.cons.inj eq
        have born := input.here List.mem_cons_self
        refine ⟨Nat.le_of_eq born,?_⟩
        intro a ha _
        rw [born]
        exact (st.past _ ha).2
    · exact st.good
  · intro x
    exact ((action.inventory.append_left zs).count_eq x).trans (all x)
  · intro empty
    have counts := action.count
    simp [ys,entering,empty] at counts
    exact ⟨counts,by simp [zs,deferred,empty]⟩

#print axioms prepare
end Ticket.Threshold
