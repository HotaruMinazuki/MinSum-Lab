import BatchLift

/-! One unscaled schedule gives 4 for outputs plus probes and 7 with
all input scans included. Both against a current-head comparator with
arbitrary redundant files and no charge for merge inputs. -/
namespace Ticket.Threshold.Packing
open Machine Machine.Raw Continuum Dyadic LSM
noncomputable section
variable {k : Schema} {xs : List IDs} {p : Fees} {obs : Answers} {j : Nat}
  {cmp : List Path.Frame}

theorem current (ok : Current.Observed k xs p obs) :
    Close xs (Resident.price k xs p) (Changing.masked k xs obs) := by
  intro i hi x hx
  by_cases live : Fresh k (arrived xs i) x
  · simpa only [Resident.price,Changing.masked,if_pos live,if_pos (And.intro hx live)] using
      ok i hi x hx live
  · simp [Resident.price,Changing.masked,live]

theorem billed (hj : j ≤ 1) (nn : Resident.Nonneg k xs p) (decay : Resident.Declines k xs p)
    (u : valid xs) (ord : LSM.Ordered k xs) (ok : Current.Observed k xs p obs)
    (hold : Resident.Holds k xs cmp) :
    let b := Latest.minimum j
    let charge := Descriptor.blocks b k xs p
    let todo := Heads.run k xs obs
    let base := Resident.expense b k xs p cmp
    Descriptor.writes charge todo + Descriptor.probes todo ≤ 4*base ∧
    Descriptor.writes charge todo ≤ 3*base ∧ Descriptor.cost charge todo ≤ 7*base := by
  let b := Latest.minimum j
  let w := Resident.price k xs p
  let a := Changing.masked k xs obs
  let cs := Changing.meter xs a
  let other := cmp.map (Resident.lift k xs)
  have cc := Resident.covers ord u hold
  have good := Changing.meter_covers u a
  obtain ⟨sum,only⟩ := rounded_cost hj u (Resident.feasible nn)
    (Resident.falling nn decay) (current ok) cc
  have low := Resident.transfer ord u b p hold
  have v := (fixed_original (weight:=fun _ => 0)).mpr cc
  have eq := identical_path k b p rfl [] (by rw [Nat.zero_add,cc.1]) v.2
  unfold Blocks.cost at low
  rw [eq] at low
  have o := (fixed_original (weight:=fun _ => 0)).mpr good
  have frozen := freeze_path b p ord u rfl [] (by rw [Nat.zero_add,good.1]) o.2
  rw [Retirement.same_bill,Retirement.same_bill] at frozen
  have read := (LSM.projection ord u (posted_fall xs obs) good).2.2
  have pay := Descriptor.aligned ord u b w
  unfold w at pay
  rw [Resident.keep_price] at pay
  obtain ⟨r,z,input⟩ := Pieces.charges ord u obs pay
  rw [Retirement.same_bill] at z
  have save := (Pieces.savings ord u obs).2
  rw [save.blocks] at z
  have fewer := r.le.trans save.lengths.2
  rw [Pieces.lsm_eq u] at z fewer
  have probe : Descriptor.probes (Pieces.tasks k xs obs) ≤ Path.reads cs := fewer.trans read
  have mat : Descriptor.writes (Descriptor.blocks b k xs p) (Pieces.tasks k xs obs) ≤
      Blocks.writesFrom b none w 0 [] cs := z.le.trans frozen
  have base : Blocks.cost b none w other ≤ Resident.expense b k xs p cmp := low
  have output := sum.trans (Nat.mul_le_mul_left 4 base)
  have writes := only.trans (Nat.mul_le_mul_left 3 base)
  have bound := (Nat.add_le_add mat probe).trans output
  have written := mat.trans writes
  rw [Heads.run_eq ord u]
  refine ⟨bound,written,?_⟩
  change Descriptor.cost (Descriptor.blocks b k xs p) (Pieces.tasks k xs obs) ≤
    7*Resident.expense b k xs p cmp
  unfold Descriptor.cost
  omega

theorem headed (nn : Resident.Nonneg k xs p) (decay : Resident.Declines k xs p)
    (u : valid xs) (ord : LSM.Ordered k xs) (ok : Current.Observed k xs p obs) :
    ∀ cmp, Resident.Holds k xs cmp →
    Descriptor.cost (Descriptor.blocks Blocks.headed k xs p) (Heads.run k xs obs) ≤
      7*Resident.expense Blocks.headed k xs p cmp :=
  fun _ h => (billed (j:=1) (by decide) nn decay u ord ok h).2.2

theorem rounded (nn : Resident.Nonneg k xs p) (decay : Resident.Declines k xs p)
    (u : valid xs) (ord : LSM.Ordered k xs) (ok : Current.Observed k xs p obs) :
    ∀ cmp, Resident.Holds k xs cmp →
    Descriptor.cost (Descriptor.blocks Blocks.rounded k xs p) (Heads.run k xs obs) ≤
      7*Resident.expense Blocks.rounded k xs p cmp := by
  have zero : Latest.minimum 0 = Blocks.rounded := by
    funext z
    simp [Latest.minimum,Blocks.rounded]
  rw [← zero]
  exact fun _ h => (billed (j:=0) (by decide) nn decay u ord ok h).2.2

#print axioms current
#print axioms billed
#print axioms headed
#print axioms rounded
end
end Ticket.Threshold.Packing
