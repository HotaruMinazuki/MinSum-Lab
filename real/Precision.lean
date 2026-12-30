import Approx
import Clipped

/-!
One natural number per observed version gives the true fee to within
one unit of the requested precision. The last bit may fluctuate. No
equality test or sign decision on a real number is required by the policy.
-/
namespace Ticket.Dyadic
open Machine Machine.Raw Continuum
noncomputable section

def Close (xs : List IDs) (p : Fees) (obs : Answers) :=
  ∀ i, i < xs.length → ∀ x ∈ arrived xs i,
    (den xs i : ℝ)*p i x ≤ (obs i x : ℝ)+1 ∧
    (obs i x : ℝ) ≤ (den xs i : ℝ)*p i x+1

/-- Existence of valid answers, including at representable prices and zero.
An implementation may instead ask for any approximation within 1/D. -/
theorem possible {xs : List IDs} {p : Fees} (nonneg : Nonnegative xs p) :
    Close xs p (fun i x => approx (den xs i) p i x) := by
  intro i hi x hx
  refine ⟨(Nat.lt_floor_add_one _).le,?_⟩
  have le := Nat.floor_le (mul_nonneg (Nat.cast_nonneg (α:=ℝ) (den xs i)) (nonneg i hi x hx))
  unfold approx
  linarith

theorem expand {a b : Nat} (dvd : a ∣ b) : (a : ℝ) * ↑(b/a) = (b : ℝ) := by
  rw [← Nat.cast_mul,Nat.mul_div_cancel' dvd]

theorem lower {xs : List IDs} {p : Fees} {obs : Answers}
    (fall : Continuum.Falling xs p) (ok : Close xs p obs)
    {i : Nat} (hi : i < xs.length) {x : Nat} (hx : x ∈ arrived xs i) :
    (den xs i : ℝ)*p i x ≤ (clip xs obs i x : ℝ) := by
  induction i with
  | zero =>
    rw [clip,Nat.cast_add,Nat.cast_one]
    exact (ok 0 hi x hx).1
  | succ i ih =>
    have now := (ok (i+1) hi x hx).1
    rw [clip]
    split
    · rename_i old
      have scale := expand (divisible xs (Nat.le_succ i))
      have entry := ih (by omega) old
      have le := fall old (Nat.le_succ i) hi
      rw [Nat.cast_min,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      apply le_min now
      calc
        _ ≤ (den xs (i+1) : ℝ) * p i x :=
          mul_le_mul_of_nonneg_left le (Nat.cast_nonneg _)
        _ = (den xs i : ℝ) * p i x * ↑(den xs (i+1)/den xs i) := by
          rw [mul_right_comm,scale]
        _ ≤ _ := mul_le_mul_of_nonneg_right entry (Nat.cast_nonneg _)
    · rw [Nat.cast_add,Nat.cast_one]
      exact now

theorem upper {xs : List IDs} {p : Fees} {obs : Answers} (ok : Close xs p obs)
    {i : Nat} (hi : i < xs.length) {x : Nat} (hx : x ∈ arrived xs i) :
    (clip xs obs i x : ℝ) ≤ (den xs i : ℝ)*p i x+2 := by
  have a := (Nat.cast_le (α:=ℝ)).mpr (clipped xs obs i x)
  rw [Nat.cast_add,Nat.cast_one] at a
  linarith only [a,(ok i hi x hx).2]

theorem compare {xs : List IDs} {p : Fees} {obs : Answers}
    (fall : Continuum.Falling xs p) (ok : Close xs p obs)
    {i : Nat} (hi : i < xs.length) {x : Nat} (hx : x ∈ arrived xs i) :
    let q := den xs xs.length
    (q : ℝ) * p i x ≤ (posted xs obs i x : ℝ) ∧
    posted xs obs i x ≤ approx q p i x + error xs q i := by
  let q := den xs xs.length
  let u := q/den xs i
  have scale : (den xs i : ℝ) * (u : ℝ) = (q : ℝ) := expand (divisible xs (Nat.le_of_lt hi))
  have eq : (den xs i : ℝ) * p i x * u = (q : ℝ)*p i x := by rw [mul_right_comm,scale]
  have lo := mul_le_mul_of_nonneg_right (lower fall ok hi hx) (Nat.cast_nonneg (α:=ℝ) u)
  have up := mul_le_mul_of_nonneg_right (upper ok hi hx) (Nat.cast_nonneg (α:=ℝ) u)
  rw [eq,← Nat.cast_mul] at lo
  rw [add_mul,eq,← Nat.cast_mul] at up
  refine ⟨lo,?_⟩
  have next : (q : ℝ)*p i x < (approx q p i x : ℝ)+1 := Nat.lt_floor_add_one _
  have bound : clip xs obs i x*u < approx q p i x + 2*u + 1 := by
    apply (Nat.cast_lt (α:=ℝ)).mp
    rw [Nat.cast_add,Nat.cast_one,Nat.cast_add,Nat.cast_mul 2 u,Nat.cast_ofNat]
    linarith only [up,next]
  exact Nat.le_of_lt_succ bound

#print axioms Ticket.Dyadic.possible
#print axioms Ticket.Dyadic.compare
end
end Ticket.Dyadic
