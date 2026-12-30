import Latest
import QuickResult

/-! All new file sets are identical, so every payload and integer block
charge survives pruning without a roundoff or a second materialization. -/
namespace Ticket.LSM.Discard
open Machine Machine.Raw Continuum

theorem Saves.real {old prev : Path.Frame} {cs ds : List Path.Frame}
    (s : Saves old prev cs ds) (k : Mode) (p : Fees) (i : Nat) :
    Continuum.buildFrom k p i old cs = Continuum.buildFrom k p i prev ds := by
  induction s generalizing i with
  | nil => rfl
  | cons same _ _ ih =>
    rw [Continuum.buildFrom,Continuum.buildFrom,same,ih]

theorem Saves.blocks {old prev : Path.Frame} {cs ds : List Path.Frame}
    (s : Saves old prev cs ds) (b : ℝ → Nat) (k : Mode) (p : Fees) (i : Nat) :
    Blocks.writesFrom b k p i old cs = Blocks.writesFrom b k p i prev ds := by
  induction s generalizing i with
  | nil => rfl
  | cons same _ _ ih =>
    rw [Blocks.writesFrom,Blocks.writesFrom,same,ih]

end Ticket.LSM.Discard

namespace Ticket.Dyadic.Latest
open Machine Machine.Raw Continuum

theorem five {k : LSM.Schema} {xs : List IDs} {p : Fees} {obs : Answers}
    (fall : Continuum.Falling xs p) (nonneg : Nonnegative xs p)
    (u : valid xs) (ord : LSM.Ordered k xs) (ok : Close xs p obs) :
    Continuum.Competitive (some k) xs p (output k xs obs) := by
  obtain ⟨legal,saves⟩ := certified u ord obs
  refine ⟨legal,?_⟩
  intro cmp cover
  apply le_trans _ ((Quick.five_real (some k) fall nonneg u ord ok).2 cmp cover)
  rw [Continuum.cost,Continuum.cost,saves.real]
  exact add_le_add le_rfl (Nat.cast_le.mpr saves.lengths.2)

theorem padded {k : LSM.Schema} {xs : List IDs} {p : Fees} {obs : Answers}
    {h : Nat} {b : ℝ → Nat} (bound : Blocks.Admissible b h)
    (fall : Continuum.Falling xs p) (nonneg : Nonnegative xs p)
    (u : valid xs) (ord : LSM.Ordered k xs) (ok : Close xs p obs) :
    let cs := output k xs obs
    Raw.Covers xs cs ∧ ∀ cmp, Raw.Covers xs cmp →
      Path.reads cs ≤ Blocks.cost b (some k) p cmp ∧
      Blocks.cost b (some k) p cs ≤ (5+h)*Blocks.cost b (some k) p cmp := by
  obtain ⟨legal,saves⟩ := certified u ord obs
  refine ⟨legal,?_⟩
  intro cmp cover
  obtain ⟨reads,budget⟩ := (Quick.padded bound (some k) fall nonneg u ord ok).2 cmp cover
  refine ⟨Nat.le_trans saves.lengths.2 reads,Nat.le_trans ?_ budget⟩
  rw [Blocks.cost,Blocks.cost,saves.blocks]
  exact Nat.add_le_add (Nat.le_refl _) saves.lengths.2

#print axioms Ticket.Dyadic.Latest.five
#print axioms Ticket.Dyadic.Latest.padded
end Ticket.Dyadic.Latest
