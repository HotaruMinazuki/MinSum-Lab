import Std

/-! Integer checks for the local-only LSM audit. No property of exact OPT
or of chronological stacking is imported into these elementary statements. -/
namespace ShadowAudit

structure State where
  a : Nat
  b : Nat
  v : Nat

def good (s : State) := 9 ≤ s.a ∧ 2 ≤ s.v ∧ s.v < s.a - 1 ∧
  s.a ≤ s.b ∧ s.b ≤ 2*s.a - 4

def successor (s : State) : State := ⟨s.b+4,2*s.b+1,s.b-s.a+3⟩

def start : State := ⟨33,38,11⟩

theorem seed : good start := by simp [good,start]

theorem stays_good {s : State} (valid : good s) : good (successor s) := by
  simp only [good,successor] at *
  omega

def layer : Nat → State
  | 0 => start
  | k+1 => successor (layer k)

theorem all_layers (n : Nat) : good (layer n) := by
  induction n with
  | zero => exact seed
  | succ n ih => exact stays_good ih

/-- The younger file expires before the older one initially, then is
selected by the first new arrival. The second new arrival inherits the
same absolute deadline as the first. Its threshold excludes the old file.
At the old-file trigger the yet younger file remains unselected. -/
theorem event_tests {s : State} (ok : good s) (t : Nat) :
    let first := s.b+1
    let second := s.b-s.a+4
    let due := t+s.a-1
    let next := successor s
    t+1 < t+s.v ∧ t+s.v < due ∧
    s.b < first ∧ first ≤ s.a+s.b ∧
    t+1 < t+s.a-2 ∧ t+s.a-2 < due ∧
    t+1+first = t+s.a-2+second ∧ due < t+1+first ∧
    0 < second ∧ second ≤ s.a ∧
    next.a = s.a+second ∧ next.b = s.b+first ∧
    next.a ≤ next.b ∧
    due+next.v = t+1+first ∧
    due+next.a-1 = t+1+first+s.a := by
  simp only [good,successor] at *
  omega

/-- A positive charge-to-be has waiting endpoint a and nominal w. The
successor file grows by at least w before or at a in either movement case. -/
theorem destination_growth {r a w oldEnd newEnd added : Nat}
    (early : r ≤ a) (held : a+w ≤ oldEnd)
    (movement : (oldEnd ≤ newEnd ∧ newEnd ≤ r + added) ∨
                oldEnd ≤ r + added) : w ≤ added := by omega

/-- Growth masks are disjoint for the same successor, as its physical
component only coarsens. This is the resulting telescoping ledger. -/
inductive Growth : Nat → Nat → Nat → Prop
  | begin (initial : Nat) : Growth initial initial 0
  | step {initial live sum fee next : Nat}
      (previous : Growth initial live sum) (gain : live + fee ≤ next) :
      Growth initial next (sum + fee)

theorem one_version {initial live sum last old total : Nat}
    (run : Growth initial live sum) (stock : live ≤ total) (cap : last ≤ old) :
    sum + last + initial ≤ total + old := by
  have telescope : initial + sum ≤ live := by
    clear stock cap
    induction run with
    | begin => omega
    | step _ gain ih => omega
  omega

structure Hit where
  left : Nat
  right : Nat
  x : Nat
  y : Nat
  rate : Nat

def ordered (a b : Hit) := a.right < b.left

def inside (a : Hit) := a.left ≤ a.x ∧ a.x ≤ a.y ∧ a.y ≤ a.right

def separated (a b : Hit) := a.y < b.x

theorem distinct_pairs {xs : List Hit} (schedule : xs.Pairwise ordered)
    (anchors : ∀ z ∈ xs, inside z) : xs.Pairwise separated := by
  apply List.Pairwise.imp_of_mem _ schedule
  intro a b ha hb ab
  have ua := anchors a ha
  have ub := anchors b hb
  unfold ordered separated inside at *
  omega

theorem pointwise {xs : List Hit} {unitRate width : Nat}
    (schedule : xs.Pairwise ordered)
    (anchors : ∀ z ∈ xs, inside z)
    (bound : ∀ z ∈ xs, z.rate ≤ unitRate)
    (packing : xs.Pairwise separated → xs.length ≤ width) :
    (xs.map Hit.rate).sum ≤ width * unitRate := by
  have cnt := packing (distinct_pairs schedule anchors)
  have h : (xs.map Hit.rate).sum ≤ xs.length * unitRate := by
    clear schedule anchors packing cnt
    induction xs with
    | nil => simp
    | cons z zs ih =>
      obtain ⟨one,rest⟩ := List.forall_mem_cons.mp bound
      have tail := ih rest
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      omega
  exact Nat.le_trans h (Nat.mul_le_mul_right unitRate cnt)

theorem width_bound {alg live initial build reads stale integral k : Nat}
    (base : alg + 2*live ≤ 5*(build+reads)+5*stale)
    (repeats : stale ≤ initial+integral) (birth : initial ≤ build)
    (bounded : integral ≤ k*reads) (nontrivial : 1 ≤ k) :
    alg + 2*live ≤ 5*((k+1)*(build+reads)) := by
  have lower := Nat.mul_le_mul_right build nontrivial
  rw [Nat.succ_mul k (build + reads), Nat.mul_add k build reads]
  omega

theorem ratio_bound {alg live localBuild build reads delta : Nat}
    (base : alg + 2*live ≤ 5*(localBuild+reads))
    (transfer : localBuild ≤ delta*build) :
    alg + 2*live ≤ 5*(delta*build+reads) := by omega

#print axioms ShadowAudit.all_layers
#print axioms ShadowAudit.event_tests
#print axioms ShadowAudit.destination_growth
#print axioms ShadowAudit.one_version
#print axioms ShadowAudit.distinct_pairs
#print axioms ShadowAudit.pointwise
#print axioms ShadowAudit.width_bound
#print axioms ShadowAudit.ratio_bound
end ShadowAudit


