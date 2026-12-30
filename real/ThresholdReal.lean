import TSAll
import Approx

/-! Three for arbitrary fixed nonnegative real weights and arbitrary
overlapping comparison covers. The integer machine handles zero prices
directly. Selection across all resolutions is noncomputable. No input bound and no additive term. -/
namespace Ticket.Threshold.RealPrice
open Machine Machine.Raw Continuum
noncomputable section

def fixedFee (w : Nat → ℝ) : Fees := fun _ => w
def tick (q : Nat) (w : Nat → ℝ) := fun x => ⌊(q : ℝ) * w x⌋₊
def tape (xs : List IDs) (w : Nat → ℝ) : Compact.Tape :=
  fun j => Threshold.online xs (tick (j+1) w) (j+1)
def strategy (xs : List IDs) (w : Nat → ℝ) := Compact.output (tape xs w) xs.length

theorem grid (xs : List IDs) (w : Nat → ℝ) (u : valid xs) (j : Nat) :
    Three xs (tick (j+1) w) (j+1) (tape xs w j) :=
  Threshold.three xs _ _ (Nat.zero_lt_succ j) u

theorem causal {w v : Nat → ℝ} {xs ys : List IDs} {n : Nat}
    (lh : n ≤ xs.length) (rh : n ≤ ys.length)
    (same : xs.take n = ys.take n) (seen : ∀ x ∈ (xs.take n).flatten, w x = v x) :
    (strategy xs w).take n = (strategy ys v).take n := by
  rw [strategy,strategy,Compact.prefix_eq _ lh,Compact.prefix_eq _ rh]
  apply Compact.causal
  intro j
  apply Threshold.online_causal (Nat.zero_lt_succ j) lh rh same
  intro x hx
  rw [tick,tick,seen x hx]

def Competes (xs : List IDs) (w : Nat → ℝ) (cs : List Path.Frame) :=
  Raw.Covers xs cs ∧ ∀ cmp, Raw.Covers xs cmp →
    Continuum.cost none (fixedFee w) cs ≤ 3 * Continuum.cost none (fixedFee w) cmp

theorem three (xs : List IDs) (w : Nat → ℝ)
    (u : valid xs) (nonneg : ∀ x ∈ xs.flatten, 0 ≤ w x) :
    Competes xs w (strategy xs w) := by
  obtain ⟨legal,often⟩ := Compact.extract (t:=tape xs w) (fun j => (grid xs w u j).1)
  have good : Nonnegative xs (fixedFee w) :=
    fun i _ x hx => nonneg x (LSM.arrived_sub xs i hx)
  refine ⟨legal,?_⟩
  intro cmp cover
  by_contra! bad
  let delta := Continuum.cost none (fixedFee w) (strategy xs w) - 3 * Continuum.cost none (fixedFee w) cmp
  have pos : 0 < delta := sub_pos.mpr bad
  obtain ⟨m,large⟩ := exists_nat_gt ((entries 0 [] (strategy xs w) : ℝ)/delta)
  obtain ⟨j,hj,eq⟩ := often m
  have big : (m : ℝ) ≤ ((j+1 : Nat) : ℝ) := Nat.cast_le.mpr (by omega)
  have small := (div_lt_iff₀ pos).mp (lt_of_lt_of_le large big)
  have current := (grid xs w u j).2 cmp cover
  change tape xs w j = strategy xs w at eq
  rw [eq,← additive,← additive] at current
  change units none (approx (j+1) (fixedFee w)) (j+1) (strategy xs w) ≤
    3*units none (approx (j+1) (fixedFee w)) (j+1) cmp at current
  have step := (Nat.cast_le (α:=ℝ)).mpr current
  rw [Nat.cast_mul,Nat.cast_ofNat] at step
  have mine := (approx_cost (cs:=strategy xs w) good none (j+1) legal).2
  have other := (approx_cost good none (j+1) cover).1
  unfold delta at small
  linarith only [mine,other,small,step]

theorem deterministic :
    ∃ f : List IDs → (Nat → ℝ) → List Path.Frame,
      (∀ xs ys w v n, n ≤ xs.length → n ≤ ys.length → xs.take n = ys.take n →
        (∀ x ∈ (xs.take n).flatten, w x = v x) → (f xs w).take n = (f ys v).take n) ∧
      ∀ xs w, valid xs → (∀ x ∈ xs.flatten, 0 ≤ w x) → Competes xs w (f xs w) :=
  ⟨strategy,fun _ _ _ _ _ lh rh same seen => causal lh rh same seen,
    fun xs w u nonneg => three xs w u nonneg⟩

#print axioms causal
#print axioms three
#print axioms deterministic
end
end Ticket.Threshold.RealPrice
