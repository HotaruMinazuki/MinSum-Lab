import FileCount
import TrimRoute

/-! Projection may accumulate logical histories. It cannot increase
the number of output files created over any prefix. -/
namespace Ticket.Machine.Whole.Count
open Raw

theorem sum_units {α : Type} (xs : List α) : total (fun _ => 1) xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change 1 + total (fun _ => 1) xs = xs.length+1
    rw [ih,Nat.add_comm]

theorem no_more (k : LSM.Schema) (u : IDs) (r : List LSM.Slot) (now : Path.Frame) :
    (Path.New (LSM.display r) (LSM.display (LSM.evolve k u r now))).length ≤
      (Path.New (LSM.virtual r) now).length := by
  let B := LSM.display (LSM.evolve k u r now)
  have uq : Path.Unique B := LSM.clean_unique _
  have nd : B.Nodup := List.Pairwise.imp
    (S:=fun a b => a ≠ b) (fun {a b} h eq => h (by subst b; exact Path.Same.refl a)) uq
  have help : total (fun _ => 1) (Path.New (LSM.display r) B) ≤
      total (fun _ => 1) ((Path.New (LSM.virtual r) now).map (LSM.frozen k u)) :=
    LSM.support (List.Pairwise.filter _ nd) (fun _ h _ => ⟨LSM.display_new h,Nat.le_refl _⟩)
  rw [sum_units,sum_units,List.length_map] at help
  exact help

theorem projected (k : LSM.Schema) (xs : List IDs) (i : Nat) (r : List LSM.Slot)
    (cs : List Path.Frame) :
    creations (LSM.display r) (LSM.projectFrom k xs i r cs) ≤
      creations (LSM.virtual r) cs := by
  induction cs generalizing i r with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    have tail := ih (i+1) (LSM.evolve k (arrived xs i) r c)
    rw [LSM.shadow_eq] at tail
    rw [LSM.projectFrom,creations,creations]
    exact Nat.add_le_add (no_more _ _ _ _) tail

theorem inevitable {xs : List IDs} {cs : List Path.Frame} (len : xs.length=cs.length)
    (served : ∀ i, ∀ hi : i < xs.length, xs[i] ≠ [] →
      0 < (cs[i]'(by omega)).length) : batches xs ≤ Path.reads cs := by
  induction xs generalizing cs with
  | nil => exact Nat.zero_le _
  | cons b bs ih =>
    cases cs with
    | nil => simp at len
    | cons c cs =>
      rw [List.length_cons,List.length_cons] at len
      have first : b≠[] → 0<c.length := served 0 (by simp)
      have tail := ih (cs:=cs) (by omega) (fun i hi => served (i+1) (by simp [hi]))
      change batches (b::bs) ≤ c.length + Path.reads cs
      rw [batches]
      split
      · omega
      · rename_i ne
        have pos := first ne
        omega

theorem comparison {xs : List IDs} {cs : List Path.Frame} (legal : Raw.Covers xs cs) :
    batches xs ≤ Path.reads cs := by
  refine inevitable legal.1 ?_
  intro i hi regular
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ regular
  have mem : xs[i] ∈ xs.take (i+1) := by
    have h : i < (xs.take (i+1)).length := by rw [List.length_take]; omega
    have h' := List.getElem_mem (l:=xs.take (i+1)) h
    rw [List.getElem_take] at h'
    exact h'
  have seen : x ∈ arrived xs i := List.mem_flatten.mpr ⟨_,mem,hx⟩
  have later : i < cs.length := by rw [← legal.1]; exact hi
  obtain ⟨f,hf,_⟩ := ((legal.2 i later).2.2 x).mp seen
  exact List.length_pos_of_mem hf

#print axioms projected
#print axioms comparison
end Ticket.Machine.Whole.Count

namespace Ticket.Threshold.Pieces
open Machine Machine.Raw Machine.Whole.Count Dyadic Changing

theorem few {xs : List IDs} (u : valid xs) (obs : Answers) (k : Versioning) :
    creations [] (run k xs obs) ≤ 2*batches xs := by
  cases k with
  | none =>
    rw [fixed_eq u,priced]
    exact count u (certified u _).steps
  | some s =>
    rw [lsm_eq u,Changing.plan,LSM.project]
    exact Nat.le_trans (projected s xs 0 [] _) (count u (certified u _).steps)

#print axioms few
end Ticket.Threshold.Pieces
