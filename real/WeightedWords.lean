import CoverCode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integer biased-word version of the separation argument, with x+1
equally likely code symbols. One symbol encodes false, x encode true. -/
namespace Ticket.Staged.Code
open CoverCode

def multiplicity (x : ℕ) : Word → ℕ
  | [] => 1
  | false :: w => multiplicity x w
  | true :: w => x * multiplicity x w

def yes : Pattern → ℕ
  | [] => 0
  | some true :: p => yes p + 1
  | _ :: p => yes p

def no : Pattern → ℕ
  | [] => 0
  | some false :: p => no p + 1
  | _ :: p => no p

theorem shape (p : Pattern) : p.length = holes p + yes p + no p := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    cases b with
    | none => simp [holes,yes,no]; omega
    | some c => cases c <;> simp [holes,yes,no] <;> omega

theorem scale {A : Type} (xs : List A) (x : ℕ) (f : A → ℕ) :
    total xs (fun i => x * f i) = x * total xs f := by
  induction xs with
  | nil => simp
  | cons a xs ih => rw [total_cons,ih,total_cons,Nat.mul_add]

theorem right_scale {A : Type} (xs : List A) (x : ℕ) (f : A → ℕ) :
    total xs (fun i => f i * x) = total xs f * x := by
  induction xs with
  | nil => simp
  | cons a xs ih => rw [total_cons,ih,total_cons,Nat.add_mul]

theorem weight (x n : ℕ) : total (words n) (multiplicity x) = (x+1)^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [words,total_append,total_map,total_map]
    simp only [multiplicity,scale,ih,pow_succ]
    ring

def bias (x : ℕ) (p : Pattern) := (x+1)^(holes p) * x^(yes p)

theorem cylinders (x : ℕ) (p : Pattern) :
    total (words p.length) (fun w => hit p w * multiplicity x w) = bias x p := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    have mul : total (words p.length) (fun w => hit p w * (x * multiplicity x w)) =
        x * bias x p := by
      rw [← ih, ← scale]
      congr 1
      funext w
      ring
    rw [List.length_cons,words,total_append,total_map,total_map]
    have hz : total (words p.length) (fun _ => 0) = 0 := total_zero _ _ (by simp)
    cases b with
    | none =>
      simp only [hit,multiplicity,mul,ih]
      simp only [bias,holes,yes,pow_succ]
      ring
    | some bit =>
      cases bit <;> simp only [hit,multiplicity, Bool.false_eq_true, Bool.true_eq_false,
        ↓reduceIte, zero_mul, hz, add_zero, zero_add, mul, ih] <;>
        simp [bias,holes,yes,pow_succ]
      all_goals ring

theorem biased_kraft (x n : ℕ) (ps : List Pattern)
    (same : ∀ p ∈ ps, p.length = n) (sep : ps.Pairwise separates) :
    total ps (bias x) ≤ (x+1)^n := by
  have expand : total ps (bias x) = total ps (fun p =>
      total (words n) (fun w => hit p w * multiplicity x w)) := by
    clear sep
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      have hp := cylinders x p
      rw [same p (by simp)] at hp
      rw [total_cons,total_cons,hp,ih (fun q h => same q (by simp [h]))]
  rw [expand,swap,←weight]
  have each : ∀ w, total ps (fun p => hit p w * multiplicity x w) ≤ multiplicity x w := by
    intro w
    rw [right_scale]
    have h := Nat.mul_le_mul_right (multiplicity x w) (one_match ps w sep)
    simpa using h
  generalize words n = ws
  induction ws with
  | nil => simp
  | cons w ws ih =>
    rw [total_cons,total_cons]
    exact Nat.add_le_add (each w) ih

#print axioms cylinders
#print axioms biased_kraft
end Ticket.Staged.Code
