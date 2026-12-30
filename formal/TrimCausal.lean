import TrimSync

namespace Ticket.Threshold.Heads
open Machine Machine.Raw Dyadic Changing LSM

theorem step_eq {k l : Schema} {s : State} {us : IDs} (i : Nat) {fresh : IDs} {f g : Nat → Nat}
    (ok : Current.Valid k us s.dir)
    (same : ∀ x ∈ fresh, k.key x = l.key x ∧ k.stamp x = l.stamp x)
    (seen : ∀ x ∈ us ++ fresh, Fresh k (us ++ fresh) x → f x = g x) :
    step k i s fresh f = step l i s fresh g ∧
      Current.Valid k (us ++ fresh) (step k i s fresh f).2.dir := by
  have updated := ok.update fresh
  refine ⟨?_,updated⟩
  have eq : Heads.fresh (Current.update k s.dir fresh) s.cache i (s.count+fresh.length) f =
      Heads.fresh (Current.update k s.dir fresh) s.cache i (s.count+fresh.length) g := by
    simp only [Heads.fresh]
    apply congrArg (Cached.Cache.mk _ _)
    apply Quick.fill_eq
    intro x hx
    have hit := updated.selected hx
    simp only [Cached.restrict,seen x hit.1 hit.2]
  simp only [step,← Current.update_eq s.dir same,respond,eq]

theorem prefix_feed (k : Schema) (obs : Answers) (c : State) (i : Nat)
    (xs : List IDs) (n : Nat) :
    (feed k obs i c xs).take n = feed k obs i c (xs.take n) := by
  induction n generalizing i c xs with
  | zero => rfl
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons b xs =>
      simp only [feed,List.take_succ_cons,ih]

theorem replay_prefix {k l : Schema} {xs rem : List IDs} {obs data : Answers}
    (keys : ∀ x ∈ xs.flatten, k.key x = l.key x ∧ k.stamp x = l.stamp x)
    (seen : ∀ i, i < xs.length → ∀ x ∈ arrived xs i, Fresh k (arrived xs i) x →
      obs i x = data i x) {c : State} {i : Nat} (ok : Current.Valid k (xs.take i).flatten c.dir)
    (after : xs.drop i = rem) :
    feed k obs i c rem = feed l data i c rem := by
  induction rem generalizing c i with
  | nil => rfl
  | cons fresh rem ih =>
    have len := congrArg List.length after
    rw [List.length_drop,List.length_cons] at len
    have inside : i < xs.length := by omega
    rw [List.drop_eq_getElem_cons inside] at after
    obtain ⟨head,tail⟩ := List.cons.inj after
    have row : fresh = get xs i := by simp [Raw.get,inside,head]
    have now : (xs.take i).flatten ++ fresh = arrived xs i := by
      rw [row,Fractional.arrived_step inside]
    have current : ∀ x ∈ (xs.take i).flatten ++ fresh, Fresh k ((xs.take i).flatten ++ fresh) x →
        obs i x = data i x := by rw [now]; exact seen i inside
    have meta : ∀ x ∈ fresh, k.key x = l.key x ∧ k.stamp x = l.stamp x :=
      fun x hx => keys x (arrived_sub xs i (now ▸ List.mem_append_right _ hx))
    obtain ⟨eq,next⟩ := step_eq (s:=c) i ok meta current
    rw [feed,feed,← eq]
    apply congrArg (List.cons _)
    exact ih (i:=i+1) (c:=(step k i c fresh (obs i)).2) (by rw [now] at next; exact next) tail

theorem causal {k l : Schema} {xs ys : List IDs} {obs data : Answers} {n : Nat}
    (same : xs.take n = ys.take n)
    (keys : ∀ x ∈ (xs.take n).flatten, k.key x = l.key x ∧ k.stamp x = l.stamp x)
    (seen : ∀ i, i < n → ∀ x ∈ arrived xs i, Fresh k (arrived xs i) x →
      obs i x = data i x) :
    (run k xs obs).take n = (run l ys data).take n := by
  rw [run,run,prefix_feed,prefix_feed,← same]
  apply replay_prefix (i:=0) (c:=begin) keys _ (Current.empty k) List.drop_zero
  intro i hi
  rw [List.length_take] at hi
  have early : i<n := by omega
  have iden : arrived (xs.take n) i = arrived xs i := by
    rw [arrived,arrived,List.take_take,Nat.min_eq_left early]
  rw [iden]
  exact seen i early

#print axioms step_eq
#print axioms causal
end Ticket.Threshold.Heads
