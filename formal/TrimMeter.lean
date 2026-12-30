import TrimDilation
import Clipped

namespace Ticket.Threshold.Changing
open Machine Machine.Raw Dyadic

def meter (xs : List IDs) (obs : Answers) :=
  online xs (posted xs obs) (den xs xs.length)

variable {k l : LSM.Schema} {xs ys : List IDs} {obs data : Answers} {n : Nat}

theorem ratio_pos {a b : Nat} (pos : 0<b) (dvd : a ∣ b) : 0<b/a := by
  have eq := Nat.mul_div_cancel' dvd
  apply Nat.lt_of_not_ge
  intro bad
  rw [Nat.eq_zero_of_le_zero bad,Nat.mul_zero] at eq
  omega

theorem clip_positive (xs : List IDs) (obs : Answers) (i x : Nat) :
    0<Dyadic.clip xs obs i x := by
  induction i with
  | zero => simp [Dyadic.clip]
  | succ i ih =>
    have growth := ratio_pos (den_pos xs (i+1)) (divisible xs (Nat.le_succ i))
    rw [Dyadic.clip]
    split
    · exact Nat.lt_min.mpr ⟨Nat.zero_lt_succ _,Nat.mul_pos ih growth⟩
    · exact Nat.zero_lt_succ _

theorem active (xs : List IDs) (obs : Answers) : Active xs (posted xs obs) := by
  intro i hi x _
  exact Nat.mul_pos (clip_positive xs obs i x)
    (ratio_pos (den_pos xs xs.length) (divisible xs (Nat.le_of_lt hi)))

theorem exact (xs : List IDs) (obs : Answers) {i : Nat} (hi : i<xs.length) (x : Nat) :
    posted xs obs i x * den xs i = Dyadic.clip xs obs i x * den xs xs.length := by
  change Dyadic.clip xs obs i x * (den xs xs.length / den xs i) * _ = _
  rw [Nat.mul_assoc,Nat.div_mul_cancel (divisible xs (Nat.le_of_lt hi))]

theorem same_meter (u : valid xs) (v : valid ys)
    (lh : n≤xs.length) (rh : n≤ys.length) (same : xs.take n=ys.take n)
    (seen : ∀ i, i<n → ∀ x, obs i x=data i x) :
    (meter xs obs).take n=(meter ys data).take n := by
  let q := den xs xs.length
  let d := den ys ys.length
  have hq := den_pos xs xs.length
  have hd := den_pos ys ys.length
  have eq : ∀ i, i<n → ∀ x, posted xs obs i x * d = posted ys data i x * q := by
    intro i hi x
    have one := exact xs obs (Nat.lt_of_lt_of_le hi lh) x
    have two := exact ys data (Nat.lt_of_lt_of_le hi rh) x
    have clip_eq : Dyadic.clip xs obs i x=Dyadic.clip ys data i x := by
      by_cases arrivedX : x ∈ arrived xs i
      · exact causal_clip same (fun j hj y _ => seen j hj y) hi arrivedX
      · cases i with
        | zero => exact congrArg Nat.succ (seen _ hi _)
        | succ i =>
          have no : x ∉ arrived xs i := fun hit => arrivedX (LSM.grow (Nat.le_succ _) hit)
          simp [Dyadic.clip,← LSM.arrived_eq same (show i<n by omega),no,seen _ hi x]
    rw [← same_den same hi,← clip_eq] at two
    apply Nat.mul_right_cancel (den_pos xs i)
    rw [Nat.mul_right_comm,one,Nat.mul_right_comm (posted ys data i x),two]
    exact Nat.mul_right_comm _ _ _
  rw [meter,meter,← scale hq hd u (active xs obs) (posted_fall xs obs),
    ← scale hd hq v (active ys data) (posted_fall ys data),Nat.mul_comm (den ys ys.length)]
  apply sample_take (Nat.mul_pos hq hd) lh rh
  apply same_drive _ (Nat.mul_le_mul_right _ lh) (Nat.mul_le_mul_right _ rh)
  intro j _ hi
  have idx := (Nat.div_lt_iff_lt_mul (Nat.mul_pos hq hd)).mpr (show j<n*(den xs xs.length*den ys ys.length) by omega)
  exact ⟨by simp only [expand,get_prefix same _ idx],funext (eq _ idx)⟩

def visible (xs : List IDs) (obs : Answers) : Answers :=
  fun i x => if x ∈ arrived xs i then obs i x else 0

def masked (k : LSM.Schema) (xs : List IDs) (obs : Answers) : Answers :=
  fun i x => if x ∈ arrived xs i ∧ LSM.Fresh k (arrived xs i) x then obs i x else 0

def priced (xs : List IDs) (obs : Answers) := meter xs (visible xs obs)
def plan (k : LSM.Schema) (xs : List IDs) (obs : Answers) :=
  LSM.project k xs (meter xs (masked k xs obs))

theorem meter_covers (u : valid xs) (obs : Answers) : Raw.Covers xs (meter xs obs) :=
  (four (den_pos xs xs.length) u (active _ _) (posted_fall _ _)).1

theorem priced_causal (u : valid xs) (v : valid ys)
    (lh : n≤xs.length) (rh : n≤ys.length) (same : xs.take n=ys.take n)
    (seen : ∀ i, i<n → ∀ x ∈ arrived xs i, obs i x=data i x) :
    (priced xs obs).take n=(priced ys data).take n := by
  apply same_meter u v lh rh same
  intro i hi x
  rw [visible,visible,← LSM.arrived_eq same hi]
  split
  · exact seen _ hi _ (by assumption)
  · rfl

theorem plan_causal (u : valid xs) (v : valid ys)
    (lh : n≤xs.length) (rh : n≤ys.length) (same : xs.take n=ys.take n)
    (keys : ∀ i, i<n → LSM.Match k l (arrived xs i))
    (seen : ∀ i, i<n → ∀ x ∈ arrived xs i, LSM.Fresh k (arrived xs i) x → obs i x=data i x) :
    (plan k xs obs).take n=(plan l ys data).take n := by
  have ok := (fixed_original (weight:=fun _ => 0)).mpr (meter_covers u (masked k xs obs))
  apply LSM.projection_causal rfl ok.2 same keys lh (by omega)
  apply same_meter u v lh rh same
  intro i hi x
  by_cases hx : x ∈ arrived xs i
  · simp only [masked,← LSM.arrived_eq same hi,← LSM.fresh_eq (keys i hi) hx]
    split
    · rename_i h
      exact seen i hi x h.1 h.2
    · rfl
  · simp [masked,← LSM.arrived_eq same hi,hx]

#print axioms same_meter
#print axioms priced_causal
#print axioms plan_causal
end Ticket.Threshold.Changing
