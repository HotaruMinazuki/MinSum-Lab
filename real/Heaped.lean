import MainResult
import HeapPrecision

/-! The heap-based implementation is defined using natural numbers only.
There is no requirement that answers be consistent across precisions. -/
namespace Ticket.Dyadic.Heaped
open Machine Machine.Raw Continuum

def output (k : Mode) (xs : List IDs) (obs : Answers) :=
  scan k obs begin 0 xs

theorem output_eq {xs : List IDs} (u : valid xs) (k : Mode) (obs : Answers) :
    output k xs obs = response k xs obs := by
  cases k with
  | none => exact raw_eq u obs
  | some k => exact projected_eq u k obs

theorem five {xs : List IDs} {p : Fees} {obs : Answers} (k : Mode)
    (fall : Continuum.Falling xs p) (nonneg : Nonnegative xs p)
    (u : valid xs) (ord : Continuum.Ordered k xs) (ok : Close xs p obs) :
    Continuum.Competitive k xs p (output k xs obs) := by
  rw [output_eq u]
  exact Dyadic.five k fall nonneg u ord ok

theorem causal {k l : Mode} {xs ys : List IDs} {obs data : Answers} {n : Nat}
    (u : valid xs) (v : valid ys) (lh : n ≤ xs.length) (rh : n ≤ ys.length)
    (same : xs.take n = ys.take n) (keys : ∀ i, i < n → Match k l (arrived xs i))
    (seen : ∀ i, i < n → ∀ x ∈ arrived xs i, obs i x = data i x) :
    (output k xs obs).take n = (output l ys data).take n := by
  rw [output_eq u,output_eq v]
  exact response_causal u v lh rh same keys seen

#print axioms Ticket.Dyadic.Heaped.output_eq
#print axioms Ticket.Dyadic.Heaped.five
#print axioms Ticket.Dyadic.Heaped.causal
end Ticket.Dyadic.Heaped
