import MeterDisk
import TrimSync

/-! The fast path has no input for past key metadata or stale prices.
It uses an explicit current directory and a clipped price hash table. -/
namespace Ticket.Threshold.Heads
open Machine Machine.Raw Continuum Dyadic Balanced LSM
noncomputable section

variable {k : Schema} {xs : List IDs} {p : Fees} {obs : Answers} {b : ℝ → Nat}

theorem verified (ord : LSM.Ordered k xs) (u : valid xs) (obs : Answers) :
    Descriptor.Reports k xs 0 [] (Pieces.live k xs obs) (run k xs obs) := by
  rw [run_eq ord u]
  exact Pieces.disk_ok ord u obs

theorem nine (bound : Blocks.Admissible b 1)
    (nn : Resident.Nonneg k xs p) (decay : Resident.Declines k xs p)
    (u : valid xs) (ord : LSM.Ordered k xs) (ok : Current.Observed k xs (scale (2/3) p) obs) :
    ∀ cmp, Resident.Holds k xs cmp →
      Descriptor.cost (Descriptor.blocks b k xs p) (run k xs obs) ≤
        9*Resident.expense b k xs p cmp := by
  rw [run_eq ord u]
  exact (Pieces.disk_nine bound nn decay u ord ok).2

theorem headed (nn : Resident.Nonneg k xs p) (decay : Resident.Declines k xs p)
    (u : valid xs) (ord : LSM.Ordered k xs) (ok : Current.Observed k xs (scale (2/3) p) obs) :
    ∀ cmp, Resident.Holds k xs cmp →
      Descriptor.cost (Descriptor.blocks Blocks.headed k xs p) (run k xs obs) ≤
        9*Resident.expense Blocks.headed k xs p cmp :=
  nine Blocks.headed_one nn decay u ord ok

#print axioms verified
#print axioms nine
#print axioms headed
end
end Ticket.Threshold.Heads
