import Blocks
import HeapViewPrecision

/-!
Transport both cost measures to a direct, unordered heap traversal.
The only allowed difference between frames is the order of files.
-/
namespace Ticket.Machine.Leftist.View
open Continuum

theorem permSum {R : Type} [AddCommMonoid R] {a b : List R} (eq : a.Perm b) :
    a.sum = b.sum := by
  induction eq with
  | nil => rfl
  | cons x _ ih => simp only [List.sum_cons,ih]
  | swap x y xs => simp only [List.sum_cons,add_left_comm]
  | trans _ _ first last => exact first.trans last

theorem Reorder.realBuild {as bs : List Path.Frame} (eq : Reorder as bs) (k : Mode)
    (p : Fees) (i : Nat) {x y : Path.Frame} (prev : x.Perm y) :
    buildFrom k p i x as = buildFrom k p i y bs := by
  induction eq generalizing i x y with
  | nil => rfl
  | cons now _ ih =>
    rw [buildFrom,buildFrom,ih _ now]
    exact congrArg (· + _) (permSum ((new_perm prev now).map _))

theorem Reorder.blockBuild {as bs : List Path.Frame} (eq : Reorder as bs)
    (blocks : ℝ → Nat) (k : Mode) (p : Fees) (i : Nat) {x y : Path.Frame} (prev : x.Perm y) :
    Blocks.writesFrom blocks k p i x as = Blocks.writesFrom blocks k p i y bs := by
  induction eq generalizing i x y with
  | nil => rfl
  | cons now _ ih =>
    rw [Blocks.writesFrom,Blocks.writesFrom,ih _ now]
    exact congrArg (· + _) (permSum ((new_perm prev now).map _))

end Ticket.Machine.Leftist.View

namespace Ticket.Dyadic.Quick
open Machine Machine.Raw Machine.Leftist.View Continuum

theorem transfer {xs : List IDs} (u : valid xs) (k : Mode) (obs : Answers) :
    Reorder (output k xs obs) (response k xs obs) := by
  cases k with
  | none => exact raw_perm u obs
  | some k => exact projected_perm u k obs

theorem five_real {xs : List IDs} {p : Fees} {obs : Answers} (k : Mode)
    (fall : Continuum.Falling xs p) (nonneg : Nonnegative xs p)
    (u : valid xs) (ord : Continuum.Ordered k xs) (ok : Close xs p obs) :
    Continuum.Competitive k xs p (output k xs obs) := by
  have eq := transfer u k obs
  obtain ⟨good,five⟩ := Dyadic.five k fall nonneg u ord ok
  refine ⟨eq.covers good,?_⟩
  intro cmp cover
  rw [Continuum.cost,eq.realBuild k p 0 List.Perm.nil,eq.reads]
  exact five cmp cover

theorem padded {xs : List IDs} {p : Fees} {obs : Answers} {h : Nat} {blocks : ℝ → Nat}
    (bound : Blocks.Admissible blocks h) (k : Mode)
    (fall : Continuum.Falling xs p) (nonneg : Nonnegative xs p)
    (u : valid xs) (ord : Continuum.Ordered k xs) (ok : Close xs p obs) :
    let cs := output k xs obs
    Raw.Covers xs cs ∧ ∀ cmp, Raw.Covers xs cmp →
      Path.reads cs ≤ Blocks.cost blocks k p cmp ∧
      Blocks.cost blocks k p cs ≤ (5+h)*Blocks.cost blocks k p cmp := by
  have eq := transfer u k obs
  have result := Blocks.padded bound k fall nonneg u ord ok
  rw [Heaped.output_eq u] at result
  refine ⟨eq.covers result.1,?_⟩
  intro cmp cover
  unfold Blocks.cost
  rw [eq.blockBuild blocks k p 0 List.Perm.nil,eq.reads]
  exact result.2 cmp cover

#print axioms Ticket.Dyadic.Quick.transfer
#print axioms Ticket.Dyadic.Quick.five_real
#print axioms Ticket.Dyadic.Quick.padded
end Ticket.Dyadic.Quick
