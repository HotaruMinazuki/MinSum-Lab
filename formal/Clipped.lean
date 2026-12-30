import Dyadic

/-! A name for a nonnegative real gives a natural number at the current
precision. If n is its answer, [n-1,n+1] contains D times the true price.
The online machine uses n+1 and clips against the previous upper bound.
The clipping makes the schedule robust to noisy last bits. -/
namespace Ticket.Dyadic
open Machine Machine.Raw Machine.Raw.Fractional

abbrev Answers := Nat → Nat → Nat

def clip (xs : List IDs) (obs : Answers) : Nat → Nat → Nat
  | 0,x => obs 0 x + 1
  | i+1,x =>
    if x ∈ arrived xs i then
      min (obs (i+1) x + 1) (clip xs obs i x * (den xs (i+1) / den xs i))
    else obs (i+1) x + 1

def tape (xs : List IDs) (obs : Answers) : Tape :=
  fun i x => ⟨clip xs obs i x,den xs i,den_pos xs i⟩

def plan (xs : List IDs) (obs : Answers) := accelerated xs (tape xs obs)
def physical (k : LSM.Schema) (xs : List IDs) (obs : Answers) :=
  LSM.Stream.schedule k xs (tape xs obs)

theorem clipped (xs : List IDs) (obs : Answers) (i x : Nat) :
    clip xs obs i x ≤ obs i x + 1 := by
  cases i with
  | zero => exact Nat.le_refl _
  | succ i =>
    rw [clip]
    split
    · exact Nat.min_le_left _ _
    · exact Nat.le_refl _

theorem decreases (xs : List IDs) (obs : Answers) :
    Decreasing xs (tape xs obs) := by
  intro x i j hx ij _
  change clip xs obs j x * den xs i ≤ clip xs obs i x * den xs j
  induction j with
  | zero =>
    have eq : i = 0 := by omega
    subst i
    exact Nat.le_refl _
  | succ j ih =>
    by_cases eq : i = j+1
    · subst i
      exact Nat.le_refl _
    have before : i ≤ j := by omega
    have later := ih before (by omega)
    have old := LSM.grow before hx
    rw [clip,if_pos old]
    calc
      _ ≤ (clip xs obs j x * (den xs (j+1) / den xs j)) * den xs i :=
        Nat.mul_le_mul_right _ (Nat.min_le_right _ _)
      _ = clip xs obs j x * den xs i * (den xs (j+1) / den xs j) := by ac_rfl
      _ ≤ clip xs obs i x * den xs j * (den xs (j+1) / den xs j) :=
        Nat.mul_le_mul_right _ later
      _ = _ := by rw [Nat.mul_assoc,Nat.mul_div_cancel' (divisible xs (Nat.le_succ j))]

theorem compatible (xs : List IDs) (obs : Answers) :
    Compatible xs (tape xs obs) (den xs xs.length) :=
  fun _ inside _ _ => divisible xs (Nat.le_of_lt inside)

theorem causal_clip {xs ys : List IDs} {obs data : Answers} {n : Nat}
    (same : xs.take n = ys.take n)
    (seen : ∀ i, i < n → ∀ x ∈ arrived xs i, obs i x = data i x)
    {i : Nat} (hi : i < n) {x : Nat} (hx : x ∈ arrived xs i) :
    clip xs obs i x = clip ys data i x := by
  have eq := seen i hi x hx
  induction i with
  | zero => simp only [clip,eq]
  | succ i ih =>
    have prev : i < n := by omega
    rw [clip,clip,eq,← LSM.arrived_eq same prev,
      ← same_den same prev,← same_den same hi]
    split
    · rename_i here
      rw [ih prev here (seen i prev x here)]
    · rfl

theorem same_num {xs ys : List IDs} {obs data : Answers} {n : Nat}
    (same : xs.take n = ys.take n)
    (seen : ∀ i, i < n → ∀ x ∈ arrived xs i, obs i x = data i x) :
    ∀ i, i < n → ∀ x ∈ arrived xs i, (tape xs obs i x).num * (tape ys data i x).den =
      (tape ys data i x).num * (tape xs obs i x).den := by
  intro i hi x hx
  simp only [tape,causal_clip same seen hi hx,same_den same hi]

theorem causal {xs ys : List IDs} {obs data : Answers} {n : Nat}
    (u : valid xs) (v : valid ys) (lh : n ≤ xs.length) (rh : n ≤ ys.length)
    (same : xs.take n = ys.take n)
    (seen : ∀ i, i < n → ∀ x ∈ arrived xs i, obs i x = data i x) :
    (plan xs obs).take n = (plan ys data).take n :=
  accelerated_causal u v (decreases _ _) (decreases _ _) lh rh same (same_num same seen)

theorem physical_causal {k l : LSM.Schema} {xs ys : List IDs} {obs data : Answers} {n : Nat}
    (u : valid xs) (v : valid ys) (lh : n ≤ xs.length) (rh : n ≤ ys.length)
    (same : xs.take n = ys.take n) (keys : ∀ i, i < n → LSM.Match k l (arrived xs i))
    (seen : ∀ i, i < n → ∀ x ∈ arrived xs i, obs i x = data i x) :
    (physical k xs obs).take n = (physical l ys data).take n :=
  LSM.Stream.causal u v (decreases _ _) (decreases _ _) lh rh same keys (same_num same seen)

abbrev posted (xs : List IDs) (obs : Answers) := numerator (tape xs obs) (den xs xs.length)

theorem posted_fall (xs : List IDs) (obs : Answers) : Raw.Falling xs (posted xs obs) :=
  fall_units (decreases _ _) (compatible _ _)

theorem plan_eq {xs : List IDs} (obs : Answers) (u : valid xs) :
    plan xs obs = schedule (dynamic xs (posted xs obs) (posted_fall xs obs))
      xs (den xs xs.length) (den_pos _ _) := by
  rw [plan,accelerated_eq,onlineFees_eq u (decreases _ _),
    stream_eq (den_pos xs xs.length) u (decreases _ _) (compatible _ _)]
  rfl

theorem physical_eq {xs : List IDs} (k : LSM.Schema) (obs : Answers) (u : valid xs) :
    physical k xs obs = LSM.algorithm k xs (posted xs obs) (posted_fall xs obs)
      (den xs xs.length) (den_pos _ _) :=
  LSM.Stream.agrees (den_pos _ _) u (decreases _ _) (compatible _ _)

#print axioms Ticket.Dyadic.causal
#print axioms Ticket.Dyadic.physical_causal
#print axioms Ticket.Dyadic.plan_eq
#print axioms Ticket.Dyadic.physical_eq
end Ticket.Dyadic
