import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.List

/-! Ordered runs are read from oldest to newest. The rank potential below
is the sum of zero-based rank times mass. The accumulator counts older files.
No component identities or arrival times are used for the absorption loop. -/
namespace Ticket.Pivot
open Finset

def rankBill : ℕ → List ℝ → ℝ
  | _, [] => 0
  | i, x :: xs => i * x + rankBill (i+1) xs

theorem lower (i : ℕ) (l : List ℝ) (nn : ∀ x ∈ l, 0 ≤ x) :
    i * l.sum ≤ rankBill i l := by
  induction l generalizing i with
  | nil => simp [rankBill]
  | cons x xs ih =>
    have hx : ∀ y ∈ xs, 0 ≤ y := fun y hy => nn _ (by simp [hy])
    have m := ih (i+1) hx
    have n := List.sum_nonneg hx
    simp only [rankBill, List.sum_cons, Nat.cast_add, Nat.cast_one] at *
    linarith

theorem picked {i k : ℕ} (room : i < k) {q : ℝ} (nq : 0 ≤ q)
    (p : ℝ) (tail : List ℝ) (nn : ∀ x ∈ tail, 0 ≤ x) :
    let u := q + p + tail.sum
    u + i * u ≤ rankBill i (p :: tail) + k * q + p := by
  have h := lower (i+1) tail nn
  have s : (i : ℝ) + 1 ≤ k := by exact_mod_cast room
  have g := mul_le_mul_of_nonneg_right s nq
  simp only [rankBill, Nat.cast_add, Nat.cast_one] at *
  linarith

/-- Mandatory absorptions scan the remaining prefix in reverse order. -/
noncomputable def flatten : List ℝ → ℝ → List ℝ
  | [], u => [u]
  | x :: l, u => if x ≤ u then flatten l (x+u) else u :: x :: l

def outCost : List ℝ → ℝ
  | [] => 0
  | x :: l => ((l.length : ℝ)+1) * x + rankBill 0 l.reverse

theorem snoc (l : List ℝ) (x : ℝ) (i : ℕ) :
    rankBill i (l ++ [x]) = rankBill i l + (i+l.length : ℝ)*x := by
  induction l generalizing i with
  | nil => simp [rankBill]
  | cons a l ih =>
    simp only [List.cons_append, rankBill, ih, List.length_cons, Nat.cast_add, Nat.cast_one]
    ring

theorem absorbed (l : List ℝ) (u : ℝ) :
    outCost (flatten l u) ≤ ((l.length : ℝ)+1)*u + rankBill 0 l.reverse := by
  induction l generalizing u with
  | nil => simp [flatten, outCost]
  | cons a l ih =>
    rw [flatten]
    split
    · rename_i small
      simp only [List.reverse_cons, snoc, List.length_cons, List.length_reverse,
        Nat.cast_zero, Nat.cast_add, Nat.cast_one]
      linarith [ih (a+u)]
    · exact le_rfl

/-- All old blocks that can send forward weight to a single fixed column
have to straddle its birth. Ordered disjoint blocks imply uniqueness. -/
theorem straddle {s e : ℕ → ℕ} (ord : ∀ i j, i < j → e i < s j)
    {u i j : ℕ} (a : s i ≤ u) (b : u ≤ e i) (c : s j ≤ u) (d : u ≤ e j) :
    i = j := by
  rcases lt_trichotomy i j with l | eq | g
  · exact False.elim ((not_le_of_gt (ord i j l)) (c.trans b))
  · exact eq
  · exact False.elim ((not_le_of_gt (ord j i g)) (a.trans d))

variable {I : Type} {S : Finset I} {p w : I → ℝ} {δ : ℝ}

theorem normalized (pos : ∀ i ∈ S, 0 < w i)
    (normal : δ * (∑ i ∈ S, (w i)⁻¹) = 1) :
    (∑ i ∈ S, δ / w i) = 1 ∧ ∀ i ∈ S, δ / w i * w i = δ := by
  constructor
  · simp_rw [div_eq_mul_inv]
    rw [← mul_sum, normal]
  · exact fun i hi => div_mul_cancel₀ _ (pos i hi).ne'

theorem per_column (paid : ∀ i ∈ S, p i * w i = δ)
    (nn : ∀ i ∈ S, 0 ≤ p i) (nd : 0 ≤ δ)
    (f : I → ℝ) (limit : ∀ i ∈ S, f i ≤ w i)
    (unique : ∀ i ∈ S, ∀ j ∈ S, f i ≠ 0 → f j ≠ 0 → i = j) :
    ∑ i ∈ S, p i * f i ≤ δ := by
  classical
  by_cases some : ∃ i ∈ S, f i ≠ 0
  · obtain ⟨i, hi, nz⟩ := some
    rw [sum_eq_single_of_mem i hi]
    · exact (mul_le_mul_of_nonneg_left (limit i hi) (nn i hi)).trans_eq (paid i hi)
    · intro j hj ne
      have z : f j = 0 := by
        by_contra n
        exact ne (unique j hj i hi n nz)
      rw [z, mul_zero]
  · have z : ∀ i ∈ S, f i = 0 := fun i hi => by
      by_contra n
      exact some ⟨i, hi, n⟩
    rw [sum_eq_zero (fun i hi => by rw [z i hi, mul_zero])]
    exact nd

#print axioms lower
#print axioms picked
#print axioms snoc
#print axioms absorbed
#print axioms straddle
#print axioms normalized
#print axioms per_column

end Ticket.Pivot
