import IoOptimal
import DescriptorProbe

/-! Bills for the stream of actions itself, with no frozen logical files
in the definitions of its tariff, input reads, writes or probes. -/
namespace Ticket.LSM.Descriptor
open Machine Machine.Raw Continuum Dyadic Machine.Leftist.View
noncomputable section

def blocks (b : ℝ → Nat) (k : Schema) (xs : List IDs) (p : Fees) : Retirement.Tariff :=
  fun i H => b ((heads k (arrived xs i) H).map (p i)).sum

theorem aligned {k : Schema} {xs : List IDs} (ord : Ordered k xs) (u : Raw.valid xs)
    (b : ℝ → Nat) (p : Fees) :
    Prices k xs (Retirement.tariff b (some k) p) (blocks b k xs p) := by
  intro i _ H nd sub
  unfold blocks Retirement.tariff
  rw [Latest.payload_sum,permSum ((price_perm ord u nd sub).map (p i))]

theorem equal {k : Schema} {xs : List IDs} (ord : Ordered k xs) (u : Raw.valid xs)
    (obs : Answers) (b : ℝ → Nat) (p : Fees) :
    Descriptor.cost (blocks b k xs p) (run k xs obs) =
      Retirement.io (Surface.payload k) b (some k) p (Latest.output k xs obs) := by
  have eq := exact_cost ord u obs (aligned ord u b p)
  rw [eq,Retirement.same_bill]
  rfl

theorem external {k : Schema} {xs : List IDs} {p : Fees} {obs : Answers}
    {h : Nat} {b : ℝ → Nat} (bound : Blocks.Admissible b (h+1))
    (fall : Continuum.Falling xs p) (nonneg : Nonnegative xs p)
    (u : valid xs) (ord : Ordered k xs) (ok : Close xs p obs) :
    let plan := run k xs obs
    Reports k xs 0 [] (Latest.output k xs obs) plan ∧
    ∀ cmp, Raw.Covers xs cmp →
      Descriptor.cost (blocks b k xs p) plan ≤ (11+2*h)*Blocks.cost b (some k) p cmp := by
  refine ⟨verified ord u obs,?_⟩
  intro cmp cover
  rw [equal ord u]
  exact (Retirement.latest bound fall nonneg u ord ok).2 cmp cover

theorem refresh {k : Schema} {xs : List IDs} {p : Fees}
    (u : valid xs) (ord : Ordered k xs) (obs : Answers)
    (every : Latest.Refreshes k xs) (nonneg : Nonnegative xs p) (j : Nat) :
    let plan := run k xs obs
    input (blocks (Latest.minimum j) k xs p) plan = 0 ∧
    ∀ cmp, Raw.Covers xs cmp →
      Descriptor.cost (blocks (Latest.minimum j) k xs p) plan ≤
        Blocks.cost (Latest.minimum j) (some k) p cmp := by
  constructor
  · rw [(exact_fees ord u obs (aligned ord u _ _)).1,Latest.free_input u ord obs every]
  · intro cmp cover
    rw [equal ord u]
    exact (Latest.optimal_io u ord obs every nonneg j).2 cmp cover

#print axioms aligned
#print axioms equal
#print axioms external
#print axioms refresh
end
end Ticket.LSM.Descriptor
