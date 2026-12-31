import PivotDrift

/-! Real-time lengths may vanish. Every input frame, including the frame
currently being simulated, still has one comparator snapshot. Service loss
and the terminal credit reserve have different roles. -/
namespace Ticket.Overflow
open Finset

variable {I : Type} {s : Finset I} {t got loss : I → ℝ}
  {k h N T B D Y W L A : ℝ}

theorem sum_clock
    (nn : ∀ i ∈ s, 0 ≤ t i)
    (overflow : ∀ i ∈ s, 0 < t i → (k+1)*t i ≤ got i + loss i)
    (free : ∀ i ∈ s, 0 ≤ got i + loss i) :
    (k+1)*(∑ i ∈ s, t i) ≤ (∑ i ∈ s, got i) + ∑ i ∈ s, loss i := by
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  rcases (nn i hi).eq_or_lt with eq | pos
  · simpa [← eq] using free i hi
  · exact overflow i hi pos

/-- Over any *part* of a service, the deficit charged to this row is at
most the drop since this issuance. This includes an unfinished last job. -/
theorem loss_at_row {x price width duration : ℝ}
    (le : price ≤ x)
    (w : 0 < width) (cut : duration ≤ width) :
    duration * ((x - price) / width) ≤ x - price := by
  calc duration * ((x - price) / width)
      ≤ width * ((x - price) / width) :=
        mul_le_mul_of_nonneg_right cut (div_nonneg (sub_nonneg.mpr le) w.le)
    _ = _ := by rw [mul_div_cancel₀ _ w.ne']

theorem loss_at_life {x : ℕ → ℝ} {defect : ℕ → ℝ}
    (nn : ∀ j, 0 ≤ x j) (step : ∀ j, defect j ≤ x j - x (j+1))
    (m : ℕ) : (∑ j ∈ range m, defect j) ≤ x 0 := by
  have a : (∑ j ∈ range m, defect j) ≤ x 0 - x m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ]
      linarith [step m]
  exact a.trans (sub_le_self _ (nn m))

/-- Finite-prefix certificate, parameterized by the *comparison* occupancy. -/
structure Bound (k h N T B D Y W L A : ℝ) : Prop where
  time_nn : 0 ≤ T
  hard : h ≤ k
  height : 0 ≤ h
  earned : (k+1)*T ≤ Y - N + D
  covered : Y ≤ B + h*T
  decay : D ≤ N
  funded : W ≤ Y
  retained : 0 ≤ L
  internal : A ≤ 4*W - 2*L

variable (u : Bound k h N T B D Y W L A)
include u

theorem partial_time : (k+1-h)*T ≤ B - N + D := by
  linarith [u.earned,u.covered]

theorem bounded_time : T ≤ B := by
  have h1 := mul_le_mul_of_nonneg_right u.hard u.time_nn
  linarith [u.earned,u.covered,u.decay]

theorem augmented :
    (k+1-h)*A ≤ 4*(k+1)*B - 4*h*(N-D) - 2*(k+1-h)*L := by
  have q : 0 ≤ k+1-h := by linarith [u.hard]
  have a : A ≤ 4*(B+h*T) - 2*L := by linarith [u.internal,u.funded,u.covered]
  have c := mul_le_mul_of_nonneg_left a q
  have v := mul_le_mul_of_nonneg_left (partial_time u) u.height
  linarith

theorem hard_cap : (k+1-h)*A ≤ 4*(k+1)*B := by
  have q : 0 ≤ k+1-h := by linarith [u.hard]
  have v := mul_nonneg q u.retained
  have e := mul_nonneg u.height (sub_nonneg.mpr u.decay)
  linarith [augmented u]

theorem no_drop (fixed : D = 0) (live : L = N) :
    (k+1-h)*(A-2*N) ≤ 4*(k+1)*(B-N) := by
  subst D L
  linarith [augmented u]

theorem twice (two : k = 2*h) : A ≤ 8*B := by
  subst k
  have nb : 0 ≤ B := u.time_nn.trans (bounded_time u)
  by_contra! contra
  have gap := mul_lt_mul_of_pos_left contra (show 0 < 2*h+1-h by linarith [u.height])
  linarith [hard_cap u]
#print axioms sum_clock
#print axioms loss_at_row
#print axioms loss_at_life
#print axioms partial_time
#print axioms bounded_time
#print axioms augmented
#print axioms hard_cap
#print axioms no_drop
#print axioms twice

end Ticket.Overflow
