import Algorithm

/-! One deterministic online map for every finite horizon. The data
access rule below obtains a valid report by floor. See Dyadic.five for
the stronger robustness theorem permitting any last-place errors. -/
namespace Ticket.MinSum
open Machine Machine.Raw Continuum
noncomputable section

abbrev Strategy := Mode → List IDs → Fees → List Path.Frame

def Online (a : Strategy) :=
  ∀ {k l : Mode} {xs ys : List IDs} {p r : Fees} {n : Nat},
    valid xs → valid ys → n ≤ xs.length → n ≤ ys.length →
    xs.take n = ys.take n →
    (∀ i, i < n → Match k l (arrived xs i)) →
    (∀ i, i < n → ∀ x ∈ arrived xs i, p i x = r i x) →
    (a k xs p).take n = (a l ys r).take n

def reports (xs : List IDs) (p : Fees) : Dyadic.Answers :=
  fun i x => approx (Dyadic.den xs i) p i x

def controller (k : Mode) (xs : List IDs) (p : Fees) :=
  Dyadic.response k xs (reports xs p)

theorem online_controller : Online controller := by
  intro k l xs ys p r n u v lh rh same keys seen
  apply Dyadic.response_causal u v lh rh same keys
  intro i hi x hx
  simp only [reports,approx,seen i hi x hx,Dyadic.same_den same hi]

/-- The strategy quantifier precedes mode, history, prices and comparator.
No additive term and no cardinality or positivity hypothesis on the batches. -/
theorem deterministic_five :
    ∃ a : Strategy, Online a ∧
      ∀ k xs p, valid xs → Continuum.Ordered k xs →
        Nonnegative xs p → Continuum.Falling xs p →
        Raw.Covers xs (a k xs p) ∧
          ∀ cmp, Raw.Covers xs cmp →
            Continuum.cost k p (a k xs p) ≤ 5 * Continuum.cost k p cmp := by
  refine ⟨controller,online_controller,?_⟩
  intro k xs p u ord nonneg fall
  exact Dyadic.five (obs:=reports xs p) k fall nonneg u ord (Dyadic.possible nonneg)

#print axioms Ticket.MinSum.online_controller
#print axioms Ticket.MinSum.deterministic_five
end
end Ticket.MinSum
