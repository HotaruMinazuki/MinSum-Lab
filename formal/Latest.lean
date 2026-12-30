import Reclaim
import WholeResult

namespace Ticket.Dyadic.Latest
open Machine Machine.Raw LSM.Discard

/-- Output of the heap controller with whole stale files discarded. -/
def output (k : LSM.Schema) (xs : List IDs) (obs : Answers) :=
  collect k xs (Quick.projected k xs obs)

theorem causal {k l : LSM.Schema} {xs ys : List IDs} {obs data : Answers} {n : Nat}
    (u : valid xs) (lh : n ≤ xs.length) (rh : n ≤ ys.length)
    (same : xs.take n = ys.take n) (keys : ∀ i, i < n → LSM.Match k l (arrived xs i))
    (seen : ∀ i, i < n → ∀ x ∈ arrived xs i, obs i x = data i x) :
    (output k xs obs).take n = (output l ys data).take n :=
  LSM.Discard.online (i:=0) (m:=n) same keys (by omega)
    (Quick.causal (k:=some k) (l:=some l) u lh rh same keys seen)

theorem certified {k : LSM.Schema} {xs : List IDs} (u : valid xs)
    (ord : LSM.Ordered k xs) (obs : Answers) :
    Raw.Covers xs (output k xs obs) ∧
    Saves [] [] (output k xs obs) (Quick.projected k xs obs) := by
  obtain ⟨fs,h,eq⟩ := Whole.quick_lsm u k obs
  rw [output,eq]
  exact safe ord u h.legal

#print axioms causal
#print axioms certified
end Ticket.Dyadic.Latest
