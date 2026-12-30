import InputIO
import ShadowController

/-! One representative per file suffices for selection, even if reading
every selected file in full. Global freshness is still required to
filter the returned rows. -/
namespace Ticket.Machine.Retirement
open Continuum Dyadic Machine.Raw LSM.Surface

theorem routed {k : LSM.Schema} {xs : List IDs} {p : Fees} {obs : Answers}
    {h : Nat} {b : ℝ → Nat} (bound : Blocks.Admissible b (h+1))
    (fall : Continuum.Falling xs p) (nonneg : Nonnegative xs p)
    (u : valid xs) (ord : LSM.Ordered k xs) (ok : Close xs p obs) :
    let cs := Latest.output k xs obs
    (∃ vs, Aligned k xs vs cs) ∧
    ∀ vs, Aligned k xs vs cs → ∀ cmp, Raw.Covers xs cmp →
      Blocks.cost b (some k) p cs + representative k vs (tariff b (some k) p) cs ≤
        (11+2*h)*Blocks.cost b (some k) p cmp := by
  refine ⟨Aligned.latest ord u obs,?_⟩
  intro vs link cmp cover
  have reads := ((Latest.padded bound fall nonneg u ord ok).2 cmp cover).1
  have result := transfer bound nonneg (Latest.five fall nonneg u ord ok) cover reads
  exact Nat.le_trans (Nat.add_le_add_left (representative_le link ord _) _) result.2.2

theorem selected {k : LSM.Schema} {xs : List IDs} {p : Fees} {obs : Answers}
    {h : Nat} {b : ℝ → Nat} (bound : Blocks.Admissible b (h+1))
    (fall : Continuum.Falling xs p) (nonneg : Nonnegative xs p)
    (u : valid xs) (ord : LSM.Ordered k xs) (ok : Close xs p obs) :
    let cs := Latest.output k xs obs
    ∀ cmp, Raw.Covers xs cmp →
      Blocks.cost b (some k) p cs +
        representative k (Shadow.plan k xs obs) (tariff b (some k) p) cs ≤
          (11+2*h)*Blocks.cost b (some k) p cmp :=
  (routed bound fall nonneg u ord ok).2 _ (Shadow.aligned ord u obs)

#print axioms routed
#print axioms selected
end Ticket.Machine.Retirement
