import MeterResident
import TrimDevice

/-! The online competitive bounds refer to the program that updates
a finite row cache, cuts spans, jumps between wakes, and freezes files. -/
namespace Ticket.Threshold.Pieces
open Machine Machine.Raw Continuum Dyadic Balanced
noncomputable section

variable {k l : Mode} {xs ys : List IDs} {p : Fees} {obs data : Answers} {n : Nat}

theorem response_eq (u : valid xs) : run k xs obs = Measured.response k xs obs := by
  cases k with
  | none => exact fixed_eq u obs
  | some s => exact lsm_eq u obs s

theorem causal (u : valid xs) (v : valid ys)
    (lh : n≤xs.length) (rh : n≤ys.length) (same : xs.take n=ys.take n)
    (keys : ∀ i, i<n → Match k l (arrived xs i))
    (seen : ∀ i, i<n → ∀ x ∈ arrived xs i, obs i x=data i x) :
    (run k xs obs).take n=(run l ys data).take n := by
  rw [response_eq u,response_eq v]
  exact Measured.causal u v lh rh same keys seen

theorem fixed_three {w : Nat → ℝ}
    (nn : ∀ x ∈ xs.flatten, 0 ≤ w x) (u : valid xs) (ok : Close xs (fun _ => w) obs) :
    let out := run none xs obs
    Raw.Covers xs out ∧ ∀ cmp, Raw.Covers xs cmp →
      Continuum.cost none (fun _ => w) out ≤ 3 * Continuum.cost none (fun _ => w) cmp ∧
      buildFrom none (fun _ => w) 0 [] out ≤ 2 * Continuum.cost none (fun _ => w) cmp := by
  rw [response_eq u]
  exact Measured.fixed_three nn u ok

theorem effective (fall : Continuum.Falling xs p) (nn : Nonnegative xs p)
    (u : valid xs) (ord : Continuum.Ordered k xs) (ok : Close xs (scale α p) obs) :
    Raw.Covers xs (run k xs obs) ∧ ∀ cmp, Raw.Covers xs cmp →
      Continuum.cost k p (run k xs obs) ≤ (2+Real.sqrt 3) * Continuum.cost k p cmp := by
  rw [response_eq u]
  exact Measured.effective fall nn u ord ok

open LSM.Resident
theorem resident {s : LSM.Schema} (nn : Nonneg s xs p) (decay : Declines s xs p)
    (u : valid xs) (ord : LSM.Ordered s xs) (ok : LSM.Current.Observed s xs (scale α p) obs) :
    let out := run (some s) xs obs
    LSM.Resident.Holds s xs out ∧ ∀ cmp, LSM.Resident.Holds s xs cmp →
      invoice s xs p out ≤ (2+Real.sqrt 3)*invoice s xs p cmp := by
  rw [lsm_eq u]
  exact measured nn decay u ord ok

#print axioms response_eq
#print axioms causal
#print axioms fixed_three
#print axioms effective
#print axioms resident
end
end Ticket.Threshold.Pieces
