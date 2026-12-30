import BalanceGrid
import Mathlib.Data.Real.Sqrt

/-! Balance service length and query length. The two inequalities in
BalanceGrid concern the very same path, so it is legitimate to combine
them after fixing the service rate. -/
namespace Ticket.Threshold.Balanced
open Machine Machine.Raw Continuum
noncomputable section

def scale (a : ℝ) (p : Fees) : Fees := fun i x => a * p i x
def α : ℝ := Real.sqrt 3 - 1
def factor : ℝ := 2 + Real.sqrt 3
def policy (k : Mode) (xs : List IDs) (p : Fees) := select k xs (scale α p)

variable {k l : Mode} {xs ys : List IDs} {p r : Fees} {n : Nat}

theorem alpha_ok : 0 < α ∧ α ≤ 1 ∧ α*factor = 2+α ∧ factor = 3+α := by
  have large : (1:ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have small : Real.sqrt 3 ≤ (2:ℝ) := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have eq := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  unfold α factor
  refine ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem scale_sum {T : Type} (f g : T → ℝ) (a : ℝ) (xs : List T)
    (e : ∀ x, g x = a * f x) : (xs.map g).sum = a * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [List.map_cons,List.sum_cons,e,ih,List.map_cons,List.sum_cons,mul_add]

theorem scaled (k : Mode) (p : Fees) (a : ℝ) (i : Nat) (old : Path.Frame) (cs : path) :
    buildFrom k (scale a p) i old cs = a * buildFrom k p i old cs := by
  induction cs generalizing i old with
  | nil => simp [buildFrom]
  | cons c cs ih =>
    rw [buildFrom,buildFrom,mul_add,ih]
    congr 1
    apply scale_sum
    intro f
    apply scale_sum
    intro x
    cases k with
    | none => rfl
    | some s =>
      change (if LSM.Fresh s f x then a * p i x else 0) = a * (if LSM.Fresh s f x then p i x else 0)
      split <;> simp

theorem fall_scale {a : ℝ} (pos : 0≤a) (fall : Continuum.Falling xs p) :
    Continuum.Falling xs (scale a p) :=
  fun hx le hi => mul_le_mul_of_nonneg_left (fall hx le hi) pos

theorem weighted {a : ℝ} (pos : 0<a) (one : a≤1) (fall : Continuum.Falling xs p)
    (nn : Nonnegative xs p) (u : valid xs) (ord : Continuum.Ordered k xs) :
    let out := select k xs (scale a p)
    Raw.Covers xs out ∧ ∀ cmp, Raw.Covers xs cmp →
      a * Continuum.cost k p out ≤
        a*(3+a)*W k p cmp + (2+a)*(Path.reads cmp : ℝ) := by
  have positive : Nonnegative xs (scale a p) :=
    fun i hi x hx => mul_nonneg pos.le (nn i hi x hx)
  obtain ⟨ok,both⟩ := separate (fall_scale pos.le fall) positive u ord
  refine ⟨ok,?_⟩
  intro cmp cover
  obtain ⟨sum,write⟩ := both cmp cover
  simp only [W,scaled] at sum write
  have first := mul_le_mul_of_nonneg_left sum pos.le
  have second := mul_le_mul_of_nonneg_left write (sub_nonneg.mpr one)
  unfold Continuum.cost W
  linarith only [first,second]

def Competes (k : Mode) (xs : List IDs) (p : Fees) (cs : path) :=
  Raw.Covers xs cs ∧ ∀ cmp, Raw.Covers xs cmp →
    Continuum.cost k p cs ≤ factor * Continuum.cost k p cmp

theorem optimal_scale (fall : Continuum.Falling xs p) (nn : Nonnegative xs p)
    (u : valid xs) (ord : Continuum.Ordered k xs) : Competes k xs p (policy k xs p) := by
  obtain ⟨pos,one,mul,add⟩ := alpha_ok
  obtain ⟨good,all⟩ := weighted pos one fall nn u ord
  refine ⟨good,?_⟩
  intro cmp cover
  have bound := all cmp cover
  rw [← add,← mul] at bound
  apply (mul_le_mul_left pos).mp
  unfold policy Continuum.cost
  rw [← mul_assoc,mul_add (α*factor)]
  exact bound

theorem online (u : valid xs) (fall : Continuum.Falling xs p)
    (lh : n ≤ xs.length) (rh : n ≤ ys.length) (same : xs.take n = ys.take n)
    (keys : ∀ i, i<n → Match k l (arrived xs i))
    (seen : ∀ i, i<n → ∀ x ∈ arrived xs i, p i x=r i x) :
    (policy k xs p).take n = (policy l ys r).take n := by
  apply causal u (fall_scale alpha_ok.1.le fall) lh rh same keys
  intro i hi x hx
  rw [scale,scale,seen i hi x hx]

theorem decreasing (fall : Continuum.Falling xs p) (nn : Nonnegative xs p) (u : valid xs) :
    Competes none xs p (policy none xs p) := optimal_scale fall nn u trivial

theorem lsm {s : LSM.Schema} (fall : Continuum.Falling xs p) (nn : Nonnegative xs p)
    (u : valid xs) (ord : LSM.Ordered s xs) :
    Competes (some s) xs p (policy (some s) xs p) := optimal_scale fall nn u ord

#print axioms alpha_ok
#print axioms weighted
#print axioms optimal_scale
#print axioms online
#print axioms decreasing
#print axioms lsm
end
end Ticket.Threshold.Balanced
