import Pivot

/-! One-step conditional expectation bound and telescoping for any finite
prefix. Comparator columns may overlap. The weight assigned to each pivot is
split among forward columns and backward incidences before the draw. -/
namespace Ticket.Pivot
open Finset
variable {I C : Type} {s : Finset I} {cols : Finset C} {p : I → ℝ}

def avg (s : Finset I) (p f : I → ℝ) := ∑ i ∈ s, p i * f i

theorem forward {f : C → I → ℝ} {δ : ℝ}
    (one : ∀ c ∈ cols, avg s p (f c) ≤ δ) :
    avg s p (fun i => ∑ c ∈ cols, f c i) ≤ cols.card * δ := by
  unfold avg at *
  simp_rw [mul_sum]
  rw [sum_comm]
  simpa using sum_le_sum one

theorem one_step {a r d w bwd fwd : I → ℝ}
    {k h α δ q orig before gap fee : ℝ}
    (pn : ∀ i ∈ s, 0 ≤ p i) (ps : ∑ i ∈ s, p i = 1)
    (price : avg s p w = k * δ)
    (parts : ∀ i ∈ s, w i = bwd i + fwd i)
    (f : avg s p fwd ≤ (h-1) * δ)
    (rank : ∀ i ∈ s, a i + r i ≤ orig + k*q + w i)
    (columns : gap ≤ before + fee - q)
    (back : ∀ i ∈ s, d i + bwd i ≤ gap)
    (na : 0 ≤ α) (ratio : α * (k-h+1) = k) :
    avg s p (fun i => a i + r i + α*d i) ≤
      orig + α*before + α*fee + (k-α)*q := by
  have b : (k-h+1)*δ ≤ avg s p bwd := by
    have t : avg s p w = avg s p bwd + avg s p fwd := by
      unfold avg
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      rw [parts i hi, mul_add]
    linarith
  have fuel := mul_le_mul_of_nonneg_left b na
  rw [← mul_assoc, ratio] at fuel
  have chain : avg s p (fun i => a i + r i + α*d i) ≤
      avg s p (fun i => orig + k*q + w i + α*(before + fee - q - bwd i)) := by
    apply sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_left _ (pn i hi)
    apply add_le_add (rank i hi)
    exact mul_le_mul_of_nonneg_left (by linarith [back i hi]) na
  refine chain.trans ?_
  have eq : avg s p (fun i => orig + k*q + w i + α*(before + fee - q - bwd i)) =
      (∑ i ∈ s, p i) * (orig + k*q + α*(before + fee - q)) +
        avg s p w - α * avg s p bwd := by
    unfold avg
    rw [sum_mul, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    ring
  rw [eq, ps, price]
  linarith

theorem prefix_bill {a b fresh v : ℕ → ℝ} {k α : ℝ}
    (zero : v 0 = 0) (nn : ∀ t, 0 ≤ v t)
    (step : ∀ t, a t + v (t+1) ≤ v t + α * b t + (k-α) * fresh t)
    (n : ℕ) :
    (∑ t ∈ range n, a t) ≤ k * (∑ t ∈ range n, fresh t) +
      α * ((∑ t ∈ range n, b t) - ∑ t ∈ range n, fresh t) := by
  have h : (∑ t ∈ range n, a t) + v n ≤ k * (∑ t ∈ range n, fresh t) +
      α * ((∑ t ∈ range n, b t) - ∑ t ∈ range n, fresh t) := by
    induction n with
    | zero => simp [zero]
    | succ n ih =>
      simp only [sum_range_succ]
      linarith [step n]
  exact (le_add_of_nonneg_right (nn n)).trans h

#print axioms forward
#print axioms one_step
#print axioms prefix_bill

end Ticket.Pivot
