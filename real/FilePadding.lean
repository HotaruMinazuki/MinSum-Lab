import FileSurface
import MeterFast

/-! A per-creation bound for the cumulative rounding loss. -/
namespace Ticket.Blocks
open Machine Machine.Raw Machine.Whole.Count Continuum Dyadic
noncomputable section

theorem count_padding {xs : List IDs} {p : Fees} {s : Path.Input} {h : Nat} {blocks : ℝ → Nat}
    (bound : Admissible blocks h) (nonneg : Nonnegative xs p) (k : Mode)
    (born : s.born = birth xs) {i : Nat} (prev : Path.Frame) {cs : List Path.Frame}
    (stop : i+cs.length ≤ xs.length) (good : Path.OriginalFrom s i cs) :
    buildFrom k p i prev cs ≤ (writesFrom blocks k p i prev cs : ℝ) ∧
    (writesFrom blocks k p i prev cs : ℝ) ≤
      buildFrom k p i prev cs + (creations prev cs : ℝ)*h := by
  induction cs generalizing i prev with
  | nil => simp [writesFrom,buildFrom,creations]
  | cons c cs ih =>
    rw [List.length_cons] at stop
    have inside : i < xs.length := by omega
    obtain ⟨head,tail⟩ := good
    have sub := LSM.subset_frame born inside head
    obtain ⟨lo,hi⟩ := ih c (by omega) tail
    have pay : ∀ f ∈ Path.New prev c, 0 ≤ (f.map (bill k p i f)).sum := by
      intro f hf
      apply sum_nonneg
      intro x hx
      have pos := nonneg i inside x (sub f (Path.mem_new.mp hf).1 hx)
      cases k with
      | none => exact pos
      | some s =>
        simp only [bill]
        split
        · exact pos
        · exact le_rfl
    obtain ⟨first,last⟩ := sum_blocks (f:=fun f : IDs => (f.map (bill k p i f)).sum) bound pay
    rw [buildFrom,writesFrom,creations,Nat.cast_add,Nat.cast_add,add_mul]
    exact ⟨add_le_add first lo,by linarith only [last,hi]⟩

#print axioms count_padding
end
end Ticket.Blocks

namespace Ticket.Threshold.Pieces
open Machine Machine.Raw Machine.Whole.Count Continuum Dyadic Balanced
noncomputable section

variable {xs : List IDs} {k : Mode} {p : Fees} {obs : Answers} {b : ℝ → Nat}

theorem padding (bound : Blocks.Admissible b 1) (nn : Nonnegative xs p) (u : valid xs)
    (good : Raw.Covers xs (run k xs obs)) {cmp : List Path.Frame} (legal : Raw.Covers xs cmp) :
    (Blocks.writesFrom b k p 0 [] (run k xs obs) : ℝ) ≤
      W k p (run k xs obs) + 2*(Path.reads cmp : ℝ) := by
  have f := (fixed_original (weight:=fun _ => 0)).mpr good
  have bill := (Blocks.count_padding bound nn k rfl [] (by rw [Nat.zero_add,good.1]) f.2).2
  have lim := (Nat.cast_le (α:=ℝ)).mpr ((few u obs k).trans
    (Nat.mul_le_mul_left 2 (Machine.Whole.Count.comparison legal)))
  push_cast at bill lim
  unfold W
  linarith only [bill,lim]

theorem block_five (bound : Blocks.Admissible b 1)
    (fall : Continuum.Falling xs p) (nn : Nonnegative xs p)
    (u : valid xs) (ord : Continuum.Ordered k xs) (ok : Close xs p obs) :
    let out := run k xs obs
    Raw.Covers xs out ∧ ∀ cmp, Raw.Covers xs cmp →
      Blocks.cost b k p out ≤ 5*Blocks.cost b k p cmp := by
  have data := Measured.separate fall nn u ord ok
  rw [← response_eq u] at data
  refine ⟨data.1,?_⟩
  intro cmp legal
  have high := padding bound nn u data.1 legal
  have low := (Blocks.sandwich bound nn k legal).1
  have pay := (data.2 _ legal).1
  have wpos : 0 ≤ W k p cmp := by
    have h := (Balanced.gap k nn 1 legal).1
    unfold W
    simpa only [Nat.cast_one,one_mul,mul_one] using
      (Nat.cast_nonneg (α:=ℝ) _).trans h
  apply (Nat.cast_le (α:=ℝ)).mp
  unfold Continuum.cost at low
  unfold W at high pay wpos
  unfold Blocks.cost
  unfold Blocks.cost at low
  push_cast at low ⊢
  linarith only [high,low,pay,wpos]

#print axioms padding
#print axioms block_five
end
end Ticket.Threshold.Pieces
