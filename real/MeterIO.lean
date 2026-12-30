import MeterStream
import TrimRoute

/-! Increased weight on queries covers both padding and old-file input.
The comparator pays only for outputs and probes. -/
namespace Ticket.Threshold.Pieces
open Machine Machine.Raw Continuum Dyadic Balanced
noncomputable section

variable {k : Mode} {xs : List IDs} {p : Fees} {obs : Answers} {b : ℝ → Nat}

theorem split (fall : Continuum.Falling xs p) (nn : Nonnegative xs p)
    (u : valid xs) (ord : Continuum.Ordered k xs)
    {a : ℝ} (pos : 0≤a) (ok : Close xs (scale a p) obs) :
    let out := run k xs obs
    Raw.Covers xs out ∧ ∀ cmp, Raw.Covers xs cmp →
      a*W k p out + (Path.reads out : ℝ) ≤
        4*a*W k p cmp + 3*(Path.reads cmp : ℝ) := by
  have nn' : Nonnegative xs (scale a p) :=
    fun i hi x hx => mul_nonneg pos (nn i hi x hx)
  obtain ⟨legal,both⟩ := Measured.separate (fall_scale pos fall) nn' u ord ok
  rw [response_eq u]
  refine ⟨legal,?_⟩
  intro cmp cover
  have pay := (both cmp cover).1
  simp only [W,scaled] at pay
  unfold W
  linarith only [pay]

theorem block_six (bound : Blocks.Admissible b 1)
    (fall : Continuum.Falling xs p) (nn : Nonnegative xs p)
    (u : valid xs) (ord : Continuum.Ordered k xs) (ok : Close xs (scale (1/2) p) obs) :
    let out := run k xs obs
    Raw.Covers xs out ∧ ∀ cmp, Raw.Covers xs cmp →
      Blocks.cost b k p out ≤ 6*Blocks.cost b k p cmp := by
  obtain ⟨good,pay⟩ := split fall nn u ord (by norm_num : (0:ℝ)≤1/2) ok
  refine ⟨good,?_⟩
  intro cmp legal
  have low := (Blocks.sandwich bound nn k legal).1
  have high := (Blocks.sandwich bound nn k good).2
  have core := pay cmp legal
  have writes : 0 ≤ W k p cmp := by
    have h := (Balanced.gap k nn 1 legal).1
    unfold W
    simpa only [Nat.cast_one,one_mul,mul_one] using
      (Nat.cast_nonneg (α:=ℝ) _).trans h
  apply (Nat.cast_le (α:=ℝ)).mp
  unfold Continuum.cost at low high
  unfold W at core writes
  push_cast at high ⊢
  linarith only [core,low,high,writes]

theorem nine (bound : Blocks.Admissible b 1)
    (fall : Continuum.Falling xs p) (nn : Nonnegative xs p)
    (u : valid xs) (ord : Continuum.Ordered k xs) (ok : Close xs (scale (2/3) p) obs) :
    let out := run k xs obs
    Raw.Covers xs out ∧ ∀ cmp, Raw.Covers xs cmp →
      2*Blocks.writesFrom b k p 0 [] out + Path.reads out ≤ 9*Blocks.cost b k p cmp := by
  obtain ⟨good,pay⟩ := split fall nn u ord (by norm_num : (0:ℝ)≤2/3) ok
  refine ⟨good,?_⟩
  intro cmp legal
  have low := (Blocks.sandwich bound nn k legal).1
  have high := (Blocks.sandwich bound nn k good).2
  have core := pay cmp legal
  have writes : 0 ≤ W k p cmp := by
    have h := (Balanced.gap k nn 1 legal).1
    unfold W
    simpa only [Nat.cast_one,one_mul,mul_one] using
      (Nat.cast_nonneg (α:=ℝ) _).trans h
  apply (Nat.cast_le (α:=ℝ)).mp
  unfold Continuum.cost at low high
  unfold W at core writes
  unfold Blocks.cost at high
  push_cast at high ⊢
  linarith only [core,low,high,writes]

theorem retirement (bound : Blocks.Admissible b 1)
    (fall : Continuum.Falling xs p) (nn : Nonnegative xs p)
    (u : valid xs) (ord : Continuum.Ordered k xs) (ok : Close xs (scale (2/3) p) obs) :
    let out := run k xs obs
    Raw.Covers xs out ∧ ∀ cmp, Raw.Covers xs cmp →
      Blocks.cost b k p out + Retirement.input (Retirement.tariff b k p) out ≤
        9*Blocks.cost b k p cmp := by
  obtain ⟨good,pay⟩ := nine bound fall nn u ord ok
  refine ⟨good,?_⟩
  intro cmp legal
  have input := Retirement.input_le good (Retirement.tariff b k p)
  rw [Retirement.same_bill] at input
  apply Nat.le_trans _ (pay cmp legal)
  unfold Blocks.cost
  omega

#print axioms split
#print axioms block_six
#print axioms nine
#print axioms retirement
end
end Ticket.Threshold.Pieces
