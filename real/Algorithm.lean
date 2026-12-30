import Effective
import PrecisionTable

/-! The single-pass cache implementation inherits the same exact factor.
Only IDs, keys, timestamps and natural observations are used in code. -/
namespace Ticket.Dyadic
open Machine Machine.Raw Continuum

theorem response_causal {k l : Mode} {xs ys : List IDs} {obs data : Answers} {n : Nat}
    (u : valid xs) (v : valid ys) (lh : n ≤ xs.length) (rh : n ≤ ys.length)
    (same : xs.take n = ys.take n) (keys : ∀ i, i < n → Match k l (arrived xs i))
    (seen : ∀ i, i < n → ∀ x ∈ arrived xs i, obs i x = data i x) :
    (response k xs obs).take n = (response l ys data).take n := by
  cases n with
  | zero => simp only [List.take_zero]
  | succ n =>
    cases k with
    | none =>
      cases l with
      | none =>
        simp only [response]
        exact Ticket.Dyadic.causal (obs:=obs) (data:=data) u v lh rh same seen
      | some l =>
        have no : False := keys 0 (Nat.zero_lt_succ n)
        exact no.elim
    | some k =>
      cases l with
      | none =>
        have no : False := keys 0 (Nat.zero_lt_succ n)
        exact no.elim
      | some l =>
        simp only [response]
        exact physical_causal (k:=k) (l:=l) (obs:=obs) (data:=data) u v lh rh same keys seen

theorem cached_five {xs : List IDs} {p : Fees} {obs : Answers}
    (fall : Continuum.Falling xs p) (nonneg : Nonnegative xs p)
    (u : valid xs) (ok : Close xs p obs) :
    Continuum.Competitive none xs p (Cached.raw xs obs) := by
  rw [Cached.raw_eq]
  exact five_decreasing fall nonneg u ok

theorem cached_lsm {s : LSM.Schema} {xs : List IDs} {p : Fees} {obs : Answers}
    (fall : Continuum.Falling xs p) (nonneg : Nonnegative xs p)
    (u : valid xs) (ord : LSM.Ordered s xs) (ok : Close xs p obs) :
    Continuum.Competitive (some s) xs p (Cached.projected s xs obs) := by
  rw [Cached.projected_eq]
  exact five_lsm fall nonneg u ord ok

#print axioms Ticket.Dyadic.response_causal
#print axioms Ticket.Dyadic.cached_five
#print axioms Ticket.Dyadic.cached_lsm
end Ticket.Dyadic
