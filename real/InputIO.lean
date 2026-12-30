import Reclaimed
import PhysicalInput

/-! Full source reads in a cold, one-probe-per-file model. Source blocks
are charged at the write-time size of the old immutable file. Even the
offline comparison cost below omits its input I/O. -/
namespace Ticket.Machine.Retirement
open Continuum Dyadic Machine.Raw
noncomputable section

def tariff (b : ℝ → Nat) (k : Mode) (p : Fees) : Tariff :=
  fun i f => b (f.map (bill k p i f)).sum

theorem same_bill (b : ℝ → Nat) (k : Mode) (p : Fees) (i : Nat) (prev : Path.Frame)
    (cs : List Path.Frame) :
    writesFrom (tariff b k p) i prev cs = Blocks.writesFrom b k p i prev cs := by
  induction cs generalizing i prev with
  | nil => rfl
  | cons c cs ih =>
    rw [writesFrom,Blocks.writesFrom,ih]
    rfl

def io (rows : Rows) (b : ℝ → Nat) (k : Mode) (p : Fees) (cs : List Path.Frame) :=
  Blocks.cost b k p cs + actual rows (tariff b k p) cs

theorem transfer {xs : List IDs} {cs cmp : List Path.Frame} {k : Mode} {p : Fees}
    {b : ℝ → Nat} {h : Nat} (bound : Blocks.Admissible b (h+1))
    (nonneg : Nonnegative xs p) (five : Continuum.Competitive k xs p cs)
    (cover : Raw.Covers xs cmp) (reads : Path.reads cs ≤ Blocks.cost b k p cmp) :
    Blocks.writesFrom b k p 0 [] cs ≤ (5+h)*Blocks.cost b k p cmp ∧
    input (tariff b k p) cs ≤ Blocks.writesFrom b k p 0 [] cs ∧
    Blocks.cost b k p cs + input (tariff b k p) cs ≤
      (11+2*h)*Blocks.cost b k p cmp := by
  have lo := (Blocks.sandwich bound nonneg k cover).1
  have hi := (Blocks.sandwich bound nonneg k five.1).2
  have step := (five.2 cmp cover).trans (mul_le_mul_of_nonneg_left lo (by norm_num))
  have readH := Nat.mul_le_mul_left h reads
  have written : Blocks.writesFrom b k p 0 [] cs ≤ (5+h)*Blocks.cost b k p cmp := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    have hle := (Nat.cast_le (α:=ℝ)).mpr readH
    unfold Blocks.cost at hi
    push_cast at hi hle ⊢
    linarith only [hi,hle,step]
  have taken := input_le five.1 (tariff b k p)
  rw [same_bill] at taken
  refine ⟨written,taken,?_⟩
  rw [show 11+2*h = 2*(5+h)+1 by omega, Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
  unfold Blocks.cost at *
  omega

theorem latest {k : LSM.Schema} {xs : List IDs} {p : Fees} {obs : Answers}
    {h : Nat} {b : ℝ → Nat} (bound : Blocks.Admissible b (h+1))
    (fall : Continuum.Falling xs p) (nonneg : Nonnegative xs p)
    (u : valid xs) (ord : LSM.Ordered k xs) (ok : Close xs p obs) :
    let cs := Latest.output k xs obs
    LSM.Surface.Routed k xs cs ∧ ∀ cmp, Raw.Covers xs cmp →
      io (LSM.Surface.payload k) b (some k) p cs ≤
        (11+2*h)*Blocks.cost b (some k) p cmp := by
  have routed := LSM.Surface.latest ord u obs
  refine ⟨routed,?_⟩
  intro cmp cover
  have reads := ((Latest.padded bound fall nonneg u ord ok).2 cmp cover).1
  have result := transfer bound nonneg (Latest.five fall nonneg u ord ok) cover reads
  exact Nat.le_trans (Nat.add_le_add_left (physical_le routed _) _) result.2.2

theorem raw {xs : List IDs} {p : Fees} {obs : Answers} {h : Nat} {b : ℝ → Nat}
    (bound : Blocks.Admissible b (h+1)) (fall : Continuum.Falling xs p)
    (nonneg : Nonnegative xs p) (u : valid xs) (ok : Close xs p obs) :
    let cs := Quick.raw xs obs
    Whole.Certified xs cs ∧ ∀ cmp, Raw.Covers xs cmp →
      io id b none p cs ≤ (11+2*h)*Blocks.cost b none p cmp := by
  have whole := Whole.quick_path u obs
  refine ⟨whole,?_⟩
  intro cmp cover
  have reads := ((Quick.padded bound none fall nonneg u trivial ok).2 cmp cover).1
  have result := transfer bound nonneg (Quick.five_real none fall nonneg u trivial ok) cover reads
  exact Nat.le_trans (Nat.add_le_add_left (raw_le whole _) _) result.2.2

#print axioms same_bill
#print axioms transfer
#print axioms latest
#print axioms raw
end
end Ticket.Machine.Retirement
