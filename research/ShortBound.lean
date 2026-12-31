import TwoHost

/-! Algebra used in the finite grouped adversary. The conditional estimates
are local inequalities. Independence and the construction of the underlying
finite trees are part of the written proof. -/
namespace Ticket.Short
open Finset

/-- Normalized by the outer anchor. Thus the child anchor has mass p. -/
theorem cheap_step {m k p s e : ℝ}
    (count : m*p = k) (nm : 1 ≤ m) (ns : 0 ≤ s) :
    m*(s*p + e)*p + 2*m^2*s*p*p ≤ k*e + 3*k^2*s := by
  subst k
  have a := mul_nonneg (mul_nonneg ns (sq_nonneg p)) (mul_nonneg (show 0 ≤ m by linarith)
    (show 0 ≤ m-1 by linarith))
  linarith

/-- Adding a previous sibling group is cheap after the next geometric step. -/
theorem sibling {x H eps R : ℝ}
    (nx : 0 ≤ x) (ge : H ≤ eps*x) (nr : 2+eps ≤ eps*R) :
    H + 2*x ≤ eps*(x*R) := by
  linarith [mul_le_mul_of_nonneg_right nr nx]

theorem first_touch {u e p q v : ℝ}
    (pe : 0 ≤ e) (pp : 0 ≤ p) (p1 : p ≤ 1)
    (qp : 0 ≤ q) (q1 : q ≤ 1) (prev : v ≤ 1) :
    (u-4*e)*p + (1-p)*v ≤
    (u - q*(1+3*e))*p + q + (1-q)*(1-p)*v := by
  have x := mul_nonneg qp (mul_nonneg (sub_nonneg.mpr p1) (sub_nonneg.mpr prev))
  have y := mul_nonneg (mul_nonneg pe pp) (sub_nonneg.mpr q1)
  linarith [mul_nonneg pe pp]

def floorBill (u e p : ℝ) (s : ℕ) := (u-4*e)*(1-(1-p)^s)

theorem geometric_step {u e p q : ℝ}
    (pe : 0 ≤ e) (pp : 0 ≤ p) (p1 : p ≤ 1)
    (qp : 0 ≤ q) (q1 : q ≤ 1) (u1 : u ≤ 1) (s : ℕ) :
    floorBill u e p (s+1) ≤
    (u - q*(1+3*e))*p + q + (1-q)*(1-p)*floorBill u e p s := by
  have v : floorBill u e p s ≤ 1 := by
    unfold floorBill
    have a := pow_nonneg (sub_nonneg.mpr p1) s
    have b := pow_le_one₀ (sub_nonneg.mpr p1) (sub_le_self (1:ℝ) pp) (n := s)
    nlinarith
  refine le_trans ?_ (first_touch (u := u) pe pp p1 qp q1 v)
  unfold floorBill
  rw [pow_succ]
  exact le_of_eq (by ring)

theorem geometric_end {u e p tail : ℝ} (pe : 0 ≤ e) (u1 : u ≤ 1)
    (pp : p ≤ 1) (s : ℕ) (trunc : (1-p)^s ≤ tail) :
    u - 4*e - tail ≤ floorBill u e p s := by
  unfold floorBill
  have a := pow_nonneg (sub_nonneg.mpr pp) s
  nlinarith

theorem rent_or_buy {p e u err z : ℝ}
    (small : p ≤ e) (ne : 0 ≤ e) (nu : u ≤ 1) (nz : 0 ≤ z) (ee : 0 ≤ err) :
    min (1+p+e) (p + (1+e)*z*(u+err) + (1+e)*z*e) ≤
      min 1 (z*u) + 2*e + (e+(1+e)*err)*z + (1+e)*z*e := by
  have cross := mul_nonneg (mul_nonneg ne nz) (sub_nonneg.mpr nu)
  by_cases c : z*u ≤ 1
  · rw [min_eq_right c]
    exact (min_le_right _ _).trans (by linarith)
  · rw [min_eq_left (le_of_not_ge c)]
    apply (min_le_left _ _).trans
    have np : 0 ≤ 1+e := by linarith
    linarith [mul_nonneg (mul_nonneg np nz) ne, mul_nonneg (add_nonneg ne (mul_nonneg np ee)) nz]

theorem offline_error {u e err mean : ℝ}
    (ne : 0 ≤ e) (small : e ≤ 1) (ee : 0 ≤ err)
    (z : mean ≤ 1) :
    (u + 2*e) + 2*e + (e+(1+e)*err)*mean + (1+e)*mean*e ≤
      u + ((1+e)*err + 8*e) := by
  have np : 0 ≤ 1+e := by linarith
  have a := mul_le_mul_of_nonneg_left z (add_nonneg ne (mul_nonneg np ee))
  have b := mul_le_mul_of_nonneg_left z (mul_nonneg np ne)
  linarith [mul_le_mul_of_nonneg_left small ne]

/-- A finite prior with a lower online mean and upper witness mean contains
a hard input. No restriction on the algorithm's private random bits. -/
theorem extract {I : Type} (s : Finset I) (prior on off : I → ℝ)
    (nonempty : s.Nonempty) (pos : ∀ i ∈ s, 0 < prior i)
    {r : ℝ} (bound : r * (∑ i ∈ s, prior i * off i) ≤
      ∑ i ∈ s, prior i * on i) :
    ∃ i ∈ s, r * off i ≤ on i := by
  by_contra! bad
  rw [mul_sum] at bound
  apply (not_lt_of_ge bound)
  refine sum_lt_sum_of_nonempty nonempty ?_
  intro i hi
  rw [mul_left_comm r]
  exact mul_lt_mul_of_pos_left (bad i hi) (pos i hi)

#print axioms cheap_step
#print axioms sibling
#print axioms first_touch
#print axioms geometric_step
#print axioms geometric_end
#print axioms rent_or_buy
#print axioms offline_error
#print axioms extract
end Ticket.Short
