import CurrentCausal

/-! Prefix agreement on input identifiers, the keys and stamps revealed
at birth, and the observations on globally current rows. No equality of
future schemas or prices of obsolete rows is assumed. -/
namespace Ticket.LSM.Current
open Machine Machine.Raw Dyadic

theorem prefix_scan (k : Schema) (obs : Answers) (c : Cursor) (i : Nat)
    (xs : List IDs) (n : Nat) :
    (scan k obs c i xs).take n = scan k obs c i (xs.take n) := by
  induction n generalizing i c xs with
  | zero => rfl
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons b xs =>
      simp only [scan,List.take_succ_cons,ih]

theorem replay_prefix {k l : Schema} {xs rem : List IDs} {obs data : Answers}
    (keys : ∀ x ∈ xs.flatten, k.key x = l.key x ∧ k.stamp x = l.stamp x)
    (seen : ∀ i, i < xs.length → ∀ x ∈ arrived xs i, Fresh k (arrived xs i) x →
      obs i x = data i x) {c : Cursor} {i : Nat} (ok : Valid k c.live.seen c.directory)
    (before : c.live.seen = (xs.take i).flatten) (after : xs.drop i = rem) :
    scan k obs c i rem = scan l data c i rem := by
  induction rem generalizing c i with
  | nil => rfl
  | cons fresh rem ih =>
    have len := congrArg List.length after
    rw [List.length_drop,List.length_cons] at len
    have inside : i < xs.length := by omega
    rw [List.drop_eq_getElem_cons inside] at after
    obtain ⟨head,tail⟩ := List.cons.inj after
    have row : fresh = get xs i := by simp [Raw.get,inside,head]
    have now : c.live.seen ++ fresh = arrived xs i := by
      rw [before,row,Fractional.arrived_step inside]
    have current : ∀ x ∈ c.live.seen ++ fresh, Fresh k (c.live.seen ++ fresh) x →
        obs i x = data i x := by rw [now]; exact seen i inside
    have meta : ∀ x ∈ fresh, k.key x = l.key x ∧ k.stamp x = l.stamp x :=
      fun x hx => keys x (arrived_sub xs i (now ▸ List.mem_append_right _ hx))
    obtain ⟨eq,next⟩ := step_eq i ok meta current
    rw [scan,scan,← eq]
    apply congrArg (List.cons _)
    exact ih (i:=i+1) (c:=(step k c i fresh (obs i)).1) next now tail

theorem causal {k l : Schema} {xs ys : List IDs} {obs data : Answers} {n : Nat}
    (same : xs.take n = ys.take n)
    (keys : ∀ x ∈ (xs.take n).flatten, k.key x = l.key x ∧ k.stamp x = l.stamp x)
    (seen : ∀ i, i < n → ∀ x ∈ arrived xs i, Fresh k (arrived xs i) x →
      obs i x = data i x) :
    (run k xs obs).take n = (run l ys data).take n := by
  rw [run,run,prefix_scan,prefix_scan,← same]
  apply replay_prefix keys _ (empty k) rfl List.drop_zero
  intro i hi
  rw [List.length_take] at hi
  have early : i<n := by omega
  have iden : arrived (xs.take n) i = arrived xs i := by
    rw [arrived,arrived,List.take_take,Nat.min_eq_left early]
  rw [iden]
  exact seen i early

#print axioms prefix_scan
#print axioms replay_prefix
#print axioms causal
end Ticket.LSM.Current
