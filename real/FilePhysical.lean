import FileIO

/-! The bounded-padding result for physical jobs issued using only the
directory of current versions and natural-number price observations. -/
namespace Ticket.Threshold.Cold
open Machine Machine.Raw Continuum Dyadic Balanced LSM
noncomputable section

variable {k : Schema} {xs : List IDs} {p : Fees} {obs : Answers} {b : ℝ → Nat}

theorem transfer (bound : Blocks.Admissible b 1)
    (nn : Resident.Nonneg k xs p) (decay : Resident.Declines k xs p)
    (u : valid xs) (ord : LSM.Ordered k xs) (ok : Current.Observed k xs (scale rate p) obs) :
    ∀ cmp, Resident.Holds k xs cmp →
      (Descriptor.cost (Descriptor.blocks b k xs p) (Pieces.tasks k xs obs) : ℝ) ≤
        ratio*(Resident.expense b k xs p cmp : ℝ) := by
  have proof := budget (k:=some k) bound (Resident.falling nn decay) (Resident.feasible nn)
    u ord (Pieces.head_quotes ok)
  rw [Pieces.remask k u obs] at proof
  have pay := Descriptor.aligned ord u b (Resident.price k xs p)
  rw [Resident.keep_price] at pay
  obtain ⟨r,w,le⟩ := Pieces.charges ord u obs pay
  rw [Retirement.same_bill] at w
  have save := (Pieces.savings ord u obs).2
  rw [save.blocks] at w
  intro cmp hold
  have less := (proof.2 _ (Resident.covers ord u hold)).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Resident.transfer ord u b p hold)) pos.le)
  apply le_trans _ less
  apply Nat.cast_le.mpr
  have fewer := r.le.trans save.lengths.2
  unfold Descriptor.cost
  omega

theorem physical (bound : Blocks.Admissible b 1)
    (nn : Resident.Nonneg k xs p) (decay : Resident.Declines k xs p)
    (u : valid xs) (ord : LSM.Ordered k xs) (ok : Current.Observed k xs (scale rate p) obs) :
    let todo := Heads.run k xs obs
    Descriptor.Reports k xs 0 [] (Pieces.live k xs obs) todo ∧
    ∀ cmp, Resident.Holds k xs cmp →
      (Descriptor.cost (Descriptor.blocks b k xs p) todo : ℝ) ≤
        ratio*(Resident.expense b k xs p cmp : ℝ) := by
  refine ⟨Heads.verified ord u obs,?_⟩
  rw [Heads.run_eq ord u]
  exact transfer bound nn decay u ord ok

theorem headed (nn : Resident.Nonneg k xs p) (decay : Resident.Declines k xs p)
    (u : valid xs) (ord : LSM.Ordered k xs) (ok : Current.Observed k xs (scale rate p) obs) :
    ∀ cmp, Resident.Holds k xs cmp →
      (Descriptor.cost (Descriptor.blocks Blocks.headed k xs p) (Heads.run k xs obs) : ℝ) ≤
        (11 + Real.sqrt 17)/2*(Resident.expense Blocks.headed k xs p cmp : ℝ) :=
  (physical Blocks.headed_one nn decay u ord ok).2

theorem rounded (nn : Resident.Nonneg k xs p) (decay : Resident.Declines k xs p)
    (u : valid xs) (ord : LSM.Ordered k xs) (ok : Current.Observed k xs (scale rate p) obs) :
    ∀ cmp, Resident.Holds k xs cmp →
      (Descriptor.cost (Descriptor.blocks Blocks.rounded k xs p) (Heads.run k xs obs) : ℝ) ≤
        (11 + Real.sqrt 17)/2*(Resident.expense Blocks.rounded k xs p cmp : ℝ) :=
  (physical Blocks.rounded_one nn decay u ord ok).2

#print axioms transfer
#print axioms physical
#print axioms headed
#print axioms rounded
end
end Ticket.Threshold.Cold
