import TSThree
import Endpoint

namespace Ticket.Threshold
open Machine Machine.Raw

variable {w v : Nat → Nat} {xs ys : List IDs} {t n q : Nat}

theorem same_schedule {b : IDs} (seen : ∀ x ∈ b, w x=v x) (t s : Nat) :
    scheduleMarks w t s b = scheduleMarks v t s b := by
  induction b generalizing s with
  | nil => rfl
  | cons x b ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp seen
    rw [scheduleMarks,scheduleMarks,first,ih rest]

theorem same_step {b : IDs} (seen : ∀ x ∈ b, w x=v x) (t : Nat) (ps : List Pool) :
    execute w t b ps = execute v t b ps := by
  simp only [execute,accept,bornBox,freshTags,same_schedule seen]

theorem same_play {ins other : Nat → IDs} {a b : Nat}
    (seen : ∀ j, t ≤ j → j < t+n → ins j = other j ∧ ∀ x ∈ ins j, w x=v x)
    (left : n ≤ a) (right : n ≤ b) (ps : List Pool) :
    (play w ins t ps a).take n = (play v other t ps b).take n := by
  induction n generalizing a b t ps with
  | zero => simp
  | succ n ih =>
    obtain ⟨same,eq⟩ := seen t (Nat.le_refl _) (by omega)
    cases a with
    | zero => omega
    | succ a =>
      cases b with
      | zero => omega
      | succ b =>
        rw [play,play,List.take_succ_cons,List.take_succ_cons,← same,same_step eq]
        exact congrArg (List.cons _) (ih (fun j lo hi => seen j (by omega) (by omega))
          (by omega) (by omega) _)

theorem causal (pos : 0<q) (lh : n ≤ xs.length) (rh : n ≤ ys.length)
    (same : xs.take n = ys.take n) (seen : ∀ x ∈ (xs.take n).flatten, w x=v x) :
    (controller xs w q).take n = (controller ys v q).take n := by
  apply sample_take pos lh rh
  apply same_play _ (Nat.mul_le_mul_right q lh) (Nat.mul_le_mul_right q rh)
  intro j _ hi
  have idx := (Nat.div_lt_iff_lt_mul pos).mpr (show j<n*q by omega)
  refine ⟨by simp only [expand,get_prefix same _ idx],?_⟩
  intro x hx
  apply seen
  have eq : Raw.get (xs.take n) (j/q)=Raw.get xs (j/q) := by
    simp [Raw.get,List.getElem?_take,idx]
  apply get_mem (i:=j/q)
  rw [eq]
  unfold expand at hx
  split at hx
  · exact hx
  · contradiction

#print axioms same_step
#print axioms causal
end Ticket.Threshold
