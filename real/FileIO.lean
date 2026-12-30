import FilePadding

/-! Geometry of the cold tariff. Scale payloads by (sqrt 17 - 1)/2.
Count padding only on births of files, and charge source scans at
their original block sizes. The comparator gets free input reads. -/
namespace Ticket.Threshold.Cold
open Machine Machine.Raw Continuum Dyadic Balanced
noncomputable section

def rate : ℝ := (Real.sqrt 17 - 1)/2
def ratio : ℝ := (11 + Real.sqrt 17)/2

theorem parameters : 0 < rate ∧ rate ≤ 2 ∧ ratio = 6+rate ∧ rate*rate+rate = 4 := by
  have lo : (1:ℝ) < Real.sqrt 17 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hi : Real.sqrt 17 ≤ (5:ℝ) := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have eq := Real.sq_sqrt (show (0:ℝ) ≤ 17 by norm_num)
  unfold rate ratio
  refine ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem pos : 0 < ratio := by
  linarith only [parameters.1,parameters.2.2.1]

theorem account {x y B R z : ℝ}
    (total : rate*x + y ≤ 4*(rate*B) + 3*R)
    (written : rate*x ≤ 3*(rate*B) + 2*R)
    (charged : z ≤ x + 2*R) :
    2*z + y ≤ ratio*(B+R) := by
  obtain ⟨above,below,coeff,sq⟩ := parameters
  have both := mul_le_mul_of_nonneg_left total above.le
  have extra := mul_le_mul_of_nonneg_left written (sub_nonneg.mpr below)
  have overhead := mul_le_mul_of_nonneg_left charged above.le
  have rel := congrArg (fun x : ℝ => x*R) sq
  dsimp only at rel
  rw [coeff]
  apply le_of_mul_le_mul_left _ above
  linarith only [both,extra,overhead,rel]

variable {k : Mode} {xs : List IDs} {p : Fees} {obs : Answers} {b : ℝ → Nat}

theorem budget (bound : Blocks.Admissible b 1)
    (fall : Continuum.Falling xs p) (nn : Nonnegative xs p)
    (u : valid xs) (ord : Continuum.Ordered k xs) (ok : Close xs (scale rate p) obs) :
    let out := Pieces.run k xs obs
    Raw.Covers xs out ∧ ∀ cmp, Raw.Covers xs cmp →
      ((2*Blocks.writesFrom b k p 0 [] out + Path.reads out : Nat) : ℝ) ≤
        ratio*(Blocks.cost b k p cmp : ℝ) := by
  have nn' : Nonnegative xs (scale rate p) :=
    fun i hi x hx => mul_nonneg parameters.1.le (nn i hi x hx)
  have data := Measured.separate (fall_scale parameters.1.le fall) nn' u ord ok
  rw [← Pieces.response_eq u] at data
  refine ⟨data.1,?_⟩
  intro cmp legal
  have overhead := Pieces.padding bound nn u data.1 legal
  obtain ⟨total,written⟩ := data.2 _ legal
  simp only [W,scaled] at total written
  have low := (Blocks.sandwich bound nn k legal).1
  apply le_trans _ (mul_le_mul_of_nonneg_left low pos.le)
  unfold Continuum.cost
  push_cast
  exact account total written overhead

theorem retirement (bound : Blocks.Admissible b 1)
    (fall : Continuum.Falling xs p) (nn : Nonnegative xs p)
    (u : valid xs) (ord : Continuum.Ordered k xs) (ok : Close xs (scale rate p) obs) :
    let out := Pieces.run k xs obs
    Raw.Covers xs out ∧ ∀ cmp, Raw.Covers xs cmp →
      ((Blocks.cost b k p out + Retirement.input (Retirement.tariff b k p) out : Nat) : ℝ) ≤
        ratio*(Blocks.cost b k p cmp : ℝ) := by
  obtain ⟨good,pay⟩ := budget bound fall nn u ord ok
  refine ⟨good,?_⟩
  intro cmp legal
  have input := Retirement.input_le good (Retirement.tariff b k p)
  rw [Retirement.same_bill] at input
  apply le_trans _ (pay cmp legal)
  apply Nat.cast_le.mpr
  unfold Blocks.cost
  omega

#print axioms parameters
#print axioms account
#print axioms budget
#print axioms retirement
end
end Ticket.Threshold.Cold
