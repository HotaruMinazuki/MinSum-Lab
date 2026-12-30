import PhysicalPrice
import CurrentCausal

/-! Only the current version of a key (including a current marker) needs
a numerical observation. Fees while superseded play no role on either
side. The competitor need not cover the historical versions. -/
namespace Ticket.LSM.Current
open Machine Machine.Raw Continuum Dyadic
noncomputable section

def Observed (k : Schema) (xs : List IDs) (p : Fees) (obs : Answers) :=
  ∀ i, i < xs.length → ∀ x ∈ arrived xs i, Fresh k (arrived xs i) x →
    (den xs i : ℝ)*p i x ≤ (obs i x : ℝ)+1 ∧
    (obs i x : ℝ) ≤ (den xs i : ℝ)*p i x+1

def normalize (k : Schema) (xs : List IDs) (obs : Answers) : Answers :=
  fun i x => if Fresh k (arrived xs i) x then obs i x else 0

variable {k : Schema} {xs : List IDs} {p : Fees} {obs : Answers}

theorem accurate (ok : Observed k xs p obs) :
    Close xs (Resident.price k xs p) (normalize k xs obs) := by
  intro i hi x hx
  by_cases live : Fresh k (arrived xs i) x
  · simpa only [Resident.price,normalize,if_pos live] using ok i hi x hx live
  · simp [Resident.price,normalize,live]

theorem equivalent (ord : LSM.Ordered k xs) (u : valid xs) (obs : Answers) :
    run k xs obs = Descriptor.run k xs (normalize k xs obs) := by
  rw [← run_eq ord u]
  apply agree
  intro i _ x _ live
  exact (if_pos live).symm

theorem bounds {h : Nat} {b : ℝ → Nat} (rule : Blocks.Admissible b (h+1))
    (nn : Resident.Nonneg k xs p) (decay : Resident.Declines k xs p)
    (u : valid xs) (ord : LSM.Ordered k xs) (ok : Observed k xs p obs) :
    let plan := run k xs obs
    Descriptor.Reports k xs 0 [] (Latest.output k xs obs) plan ∧
    ∀ cmp, Resident.Holds k xs cmp →
      let price := Descriptor.blocks b k xs p
      let budget := Resident.expense b k xs p cmp
      Descriptor.probes plan ≤ budget ∧
      Descriptor.writes price plan ≤ (5+h)*budget ∧
      Descriptor.input price plan ≤ Descriptor.writes price plan ∧
      Descriptor.cost price plan ≤ (11+2*h)*budget := by
  refine ⟨verified ord u obs,?_⟩
  intro cmp hold
  have gv := Resident.covers ord u hold
  have pay := Resident.transfer ord u b p hold
  have full := Resident.feasible nn
  have fall : Continuum.Falling xs (Resident.price k xs p) := Resident.falling nn decay
  have val := accurate ok
  have fee := Descriptor.aligned ord u b (Resident.price k xs p)
  have exactB := (Descriptor.exact_fees ord u (normalize k xs obs) fee).2
  rw [Retirement.same_bill] at exactB
  have r := ((Latest.padded rule fall full u ord val).2 _ gv).1
  have w := (Retirement.transfer rule full (Latest.five fall full u ord val) gv r).1
  have ext := (Descriptor.external rule fall full u ord val).2 _ gv
  dsimp only
  rw [equivalent ord u,← Resident.keep_price b k xs p]
  refine ⟨?_,?_,Descriptor.input_le ord u _ fee,ext.trans (Nat.mul_le_mul_left _ pay)⟩
  · rw [Descriptor.exact_probes ord u]
    exact r.trans pay
  · rw [exactB]
    exact w.trans (Nat.mul_le_mul_left _ pay)

theorem eleven (nn : Resident.Nonneg k xs p) (decay : Resident.Declines k xs p)
    (u : valid xs) (ord : LSM.Ordered k xs) (ok : Observed k xs p obs) :
    ∀ cmp, Resident.Holds k xs cmp →
      Descriptor.cost (Descriptor.blocks Blocks.headed k xs p) (run k xs obs) ≤
        11 * Resident.expense Blocks.headed k xs p cmp :=
  fun cmp hold => ((bounds (h:=0) Blocks.headed_one nn decay u ord ok).2 cmp hold).2.2.2

theorem exact_refresh (u : valid xs) (ord : LSM.Ordered k xs) (obs : Answers)
    (every : Latest.Refreshes k xs) (nn : Resident.Nonneg k xs p) (j : Nat) :
    let plan := run k xs obs
    let fee := Descriptor.blocks (Latest.minimum j) k xs p
    Descriptor.input fee plan = 0 ∧
    ∀ cmp, Resident.Holds k xs cmp →
      Descriptor.cost fee plan ≤ Resident.expense (Latest.minimum j) k xs p cmp := by
  have opt := Descriptor.refresh u ord obs every (Resident.feasible nn) j
  dsimp only
  rw [run_eq ord u,← Resident.keep_price (Latest.minimum j) k xs p]
  refine ⟨opt.1,?_⟩
  intro cmp hold
  exact (opt.2 _ (Resident.covers ord u hold)).trans (Resident.transfer ord u _ _ hold)

#print axioms accurate
#print axioms equivalent
#print axioms bounds
#print axioms eleven
#print axioms exact_refresh
end
end Ticket.LSM.Current
