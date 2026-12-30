import MeterIO
import TrimPhysical

/-! Physical actions against an offline optimum that only has to keep
the current versions of keys. New output blocks, probes and selected
whole-file scans enter the bill on the online side. -/
namespace Ticket.Threshold.Pieces
open Machine Machine.Raw Continuum Dyadic Balanced LSM
noncomputable section

variable {k : Schema} {xs : List IDs} {p : Fees} {obs : Answers} {b : ℝ → Nat}

theorem head_quotes {a : ℝ} (ok : Current.Observed k xs (scale a p) obs) :
    Close xs (scale a (Resident.price k xs p)) (Changing.masked k xs obs) := by
  intro i hi x hx
  by_cases live : Fresh k (arrived xs i) x
  · simpa [Resident.price,scale,Changing.masked,hx,live] using ok i hi x hx live
  · simp [Resident.price,scale,Changing.masked,live]

theorem remask (k : Schema) (u : valid xs) (obs : Answers) :
    run (some k) xs (Changing.masked k xs obs) = run (some k) xs obs := by
  have inner : Changing.masked k xs (Changing.masked k xs obs) = Changing.masked k xs obs := by
    funext i x
    unfold Changing.masked
    split <;> rfl
  rw [lsm_eq u,lsm_eq u,Changing.plan,Changing.plan,inner]

theorem disk_nine (bound : Blocks.Admissible b 1)
    (nn : Resident.Nonneg k xs p) (decay : Resident.Declines k xs p)
    (u : valid xs) (ord : LSM.Ordered k xs) (ok : Current.Observed k xs (scale (2/3) p) obs) :
    let todo := tasks k xs obs
    Descriptor.Reports k xs 0 [] (live k xs obs) todo ∧
    ∀ cmp, Resident.Holds k xs cmp →
      Descriptor.cost (Descriptor.blocks b k xs p) todo ≤ 9*Resident.expense b k xs p cmp := by
  have proof := nine (k:=some k) bound (Resident.falling nn decay) (Resident.feasible nn)
    u ord (head_quotes ok)
  rw [remask k u obs] at proof
  have pay := Descriptor.aligned ord u b (Resident.price k xs p)
  rw [Resident.keep_price] at pay
  obtain ⟨r,w,le⟩ := charges ord u obs pay
  rw [Retirement.same_bill] at w
  have save := (savings ord u obs).2
  rw [save.blocks] at w
  refine ⟨disk_ok ord u obs,?_⟩
  intro cmp hold
  have less := (proof.2 _ (Resident.covers ord u hold)).trans
    (Nat.mul_le_mul_left 9 (Resident.transfer ord u b p hold))
  apply Nat.le_trans _ less
  have fewer := r.le.trans save.lengths.2
  unfold Descriptor.cost
  omega

theorem headed_nine (nn : Resident.Nonneg k xs p) (decay : Resident.Declines k xs p)
    (u : valid xs) (ord : LSM.Ordered k xs) (ok : Current.Observed k xs (scale (2/3) p) obs) :
    ∀ cmp, Resident.Holds k xs cmp →
      Descriptor.cost (Descriptor.blocks Blocks.headed k xs p) (tasks k xs obs) ≤
        9*Resident.expense Blocks.headed k xs p cmp :=
  (disk_nine Blocks.headed_one nn decay u ord ok).2

theorem live_real (nn : Resident.Nonneg k xs p) (decay : Resident.Declines k xs p)
    (u : valid xs) (ord : LSM.Ordered k xs) (ok : Current.Observed k xs (scale α p) obs) :
    let cs := live k xs obs
    Raw.Covers xs cs ∧ ∀ cmp, Resident.Holds k xs cmp →
      Resident.invoice k xs p cs ≤ (2+Real.sqrt 3)*Resident.invoice k xs p cmp := by
  obtain ⟨legal,saved⟩ := savings ord u obs
  refine ⟨legal,?_⟩
  intro cmp hold
  apply le_trans _ ((resident nn decay u ord ok).2 cmp hold)
  unfold Resident.invoice Continuum.cost
  rw [saved.real]
  exact add_le_add le_rfl (Nat.cast_le.mpr saved.lengths.2)

#print axioms head_quotes
#print axioms disk_nine
#print axioms headed_nine
#print axioms live_real
end
end Ticket.Threshold.Pieces
