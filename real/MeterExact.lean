import MeterPrice
import BalancePhysical

/-! The same sharp factors now follow for an algorithm driven by
natural-number answers of finite accuracy. No unbounded subsequence
selection in the program. The evaluator is charged on true prices. -/
namespace Ticket.Threshold.Measured
open Machine Machine.Raw Continuum Dyadic Balanced
noncomputable section

variable {k l : Mode} {xs ys : List IDs} {p r : Fees} {obs data : Answers} {n : Nat}

theorem separate (fall : Continuum.Falling xs p) (nn : Nonnegative xs p)
    (u : valid xs) (ord : Continuum.Ordered k xs) (ok : Close xs p obs) :
    let out := response k xs obs
    Raw.Covers xs out ∧ ∀ cmp, Raw.Covers xs cmp →
      W k p out + (Path.reads out : ℝ) ≤ 4 * W k p cmp + 3 * (Path.reads cmp : ℝ) ∧
      W k p out ≤ 3 * W k p cmp + 2 * (Path.reads cmp : ℝ) := by
  obtain ⟨good,all⟩ := grid fall u ord ok
  refine ⟨good,?_⟩
  intro cmp cover
  obtain ⟨bill,written⟩ := all cmp cover
  have middle := (Nat.cast_le (α:=ℝ)).mpr bill
  have mat := (Nat.cast_le (α:=ℝ)).mpr written
  have first := protection fall ok k good
  have a := (fixed_original (weight:=fun _ => 0)).mpr good
  have start := upper_build fall ok k rfl [] (by rw [Nat.zero_add,good.1]) a.2
  have last := (Balanced.gap k nn (den xs xs.length) cover).1
  have pos : 0 < (den xs xs.length : ℝ) := Nat.cast_pos.mpr (den_pos _ _)
  push_cast at middle mat
  unfold Continuum.cost at first
  unfold W at last ⊢
  constructor
  · apply le_of_mul_le_mul_left _ pos
    linarith only [first,middle,last]
  · apply le_of_mul_le_mul_left _ pos
    linarith only [start,mat,last]

theorem weighted {a : ℝ} (pos : 0<a) (one : a≤1) (fall : Continuum.Falling xs p)
    (nn : Nonnegative xs p) (u : valid xs) (ord : Continuum.Ordered k xs)
    (ok : Close xs (scale a p) obs) :
    let out := response k xs obs
    Raw.Covers xs out ∧ ∀ cmp, Raw.Covers xs cmp →
      a * Continuum.cost k p out ≤
        a*(3+a)*W k p cmp + (2+a)*(Path.reads cmp : ℝ) := by
  have positive : Nonnegative xs (scale a p) :=
    fun i hi x hx => mul_nonneg pos.le (nn i hi x hx)
  obtain ⟨good,both⟩ := separate (fall_scale pos.le fall) positive u ord ok
  refine ⟨good,?_⟩
  intro cmp cover
  obtain ⟨sum,write⟩ := both cmp cover
  simp only [W,scaled] at sum write
  have first := mul_le_mul_of_nonneg_left sum pos.le
  have second := mul_le_mul_of_nonneg_left write (sub_nonneg.mpr one)
  unfold Continuum.cost W
  linarith only [first,second]

theorem effective (fall : Continuum.Falling xs p) (nn : Nonnegative xs p)
    (u : valid xs) (ord : Continuum.Ordered k xs) (ok : Close xs (scale α p) obs) :
    Competes k xs p (response k xs obs) := by
  obtain ⟨pos,one,mul,add⟩ := alpha_ok
  obtain ⟨good,all⟩ := weighted pos one fall nn u ord ok
  refine ⟨good,?_⟩
  intro cmp cover
  have bound := all cmp cover
  rw [← add,← mul] at bound
  apply (mul_le_mul_left pos).mp
  unfold Continuum.cost
  rw [← mul_assoc,mul_add (α*factor)]
  exact bound

theorem decreasing (fall : Continuum.Falling xs p) (nn : Nonnegative xs p)
    (u : valid xs) (ok : Close xs (scale α p) obs) :
    Competes none xs p (response none xs obs) := effective fall nn u trivial ok

theorem lsm {s : LSM.Schema} (fall : Continuum.Falling xs p) (nn : Nonnegative xs p)
    (u : valid xs) (ord : LSM.Ordered s xs) (ok : Close xs (scale α p) obs) :
    Competes (some s) xs p (response (some s) xs obs) := effective fall nn u ord ok

def controller (k : Mode) (xs : List IDs) (p : Fees) :=
  response k xs (MinSum.reports xs (scale α p))

theorem online_controller : MinSum.Online controller := by
  intro k l xs ys p r n u v lh rh same keys seen
  apply causal u v lh rh same keys
  intro i hi x hx
  simp only [MinSum.reports,approx,scale,seen i hi x hx,same_den same hi]

theorem deterministic :
    ∃ a : MinSum.Strategy, MinSum.Online a ∧
      ∀ k xs p, valid xs → Continuum.Ordered k xs →
        Nonnegative xs p → Continuum.Falling xs p → Raw.Covers xs (a k xs p) ∧
          ∀ cmp, Raw.Covers xs cmp →
            Continuum.cost k p (a k xs p) ≤ (2 + Real.sqrt 3) * Continuum.cost k p cmp := by
  refine ⟨controller,online_controller,?_⟩
  intro k xs p u ord nn fall
  exact effective fall nn u ord (possible (fun i hi x hx =>
    mul_nonneg alpha_ok.1.le (nn i hi x hx)))

theorem deterministic_fixed :
    ∃ a : List IDs → (Nat → ℝ) → List Path.Frame,
      (∀ xs ys w v n, valid xs → valid ys → n≤xs.length → n≤ys.length →
        xs.take n=ys.take n → (∀ x ∈ (xs.take n).flatten, w x=v x) →
        (a xs w).take n=(a ys v).take n) ∧
      ∀ xs w, valid xs → (∀ x ∈ xs.flatten, 0≤w x) → Raw.Covers xs (a xs w) ∧
        ∀ cmp, Raw.Covers xs cmp →
          Continuum.cost none (fun _ => w) (a xs w) ≤
            3 * Continuum.cost none (fun _ => w) cmp := by
  refine ⟨fun xs w => response none xs (MinSum.reports xs (fun _ => w)),?_,?_⟩
  · intro xs ys w v n u y lh rh eq seen
    apply causal (k:=none) (l:=none) u y lh rh eq (fun _ _ => trivial)
    intro i hi x hx
    have sub : x ∈ (xs.take n).flatten := by
      have past : x ∈ arrived (xs.take n) i := by
        simpa [arrived,List.take_take,Nat.min_eq_left (show i+1≤n from hi)] using hx
      exact LSM.arrived_sub _ _ past
    simp only [MinSum.reports,approx,seen x sub,same_den eq hi]
  · intro xs w u nn
    have nonneg : Nonnegative xs (fun _ => w) :=
      fun i _ x hx => nn x (LSM.arrived_sub xs i hx)
    obtain ⟨good,all⟩ := fixed_three nn u (possible nonneg)
    exact ⟨good,fun cmp c => (all cmp c).1⟩

#print axioms separate
#print axioms weighted
#print axioms effective
#print axioms decreasing
#print axioms lsm
#print axioms online_controller
#print axioms deterministic
#print axioms deterministic_fixed
end
end Ticket.Threshold.Measured
