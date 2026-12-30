import RoundGrid
import LSMStream

/-! The requested precision uses the elapsed step count and the number
of versions already observed. No future denominator is an input. -/
namespace Ticket.Dyadic
open Machine Machine.Raw

def target (xs : List IDs) (i : Nat) :=
  10 * ((arrived xs i).length+1) * (i+1) * (i+2)

def bits (xs : List IDs) (i : Nat) := (target xs i).log2 + 1
def den (xs : List IDs) (i : Nat) := 2 ^ bits xs i
def error (xs : List IDs) (q i : Nat) := 2 * (q / den xs i)

theorem target_pos (xs : List IDs) (i : Nat) : 0 < target xs i :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _))
    (Nat.succ_pos _)) (Nat.succ_pos _)

theorem den_pos (xs : List IDs) (i : Nat) : 0 < den xs i :=
  Nat.pow_pos (by decide)

theorem sized (xs : List IDs) (i : Nat) : target xs i < den xs i ∧
    den xs i ≤ 2 * target xs i := by
  refine ⟨Nat.lt_log2_self,?_⟩
  rw [den,bits,Nat.pow_succ,Nat.mul_comm]
  exact Nat.mul_le_mul_left 2 (Nat.log2_self_le (Nat.ne_of_gt (target_pos _ _)))

theorem growth (xs : List IDs) {i j : Nat} (le : i ≤ j) :
    (arrived xs i).length ≤ (arrived xs j).length := by
  have eq := List.take_append_drop (i+1) (xs.take (j+1))
  rw [List.take_take,Nat.min_eq_left (show i+1 ≤ j+1 from Nat.succ_le_succ le)] at eq
  have e := congrArg List.flatten eq
  rw [List.flatten_append] at e
  unfold arrived
  rw [← e,List.length_append]
  exact Nat.le_add_right _ _

theorem divisible (xs : List IDs) {i j : Nat} (le : i ≤ j) : den xs i ∣ den xs j := by
  have increase : target xs i ≤ target xs j := Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.succ_le_succ (growth xs le)))
      (Nat.succ_le_succ le)) (Nat.add_le_add_right le 2)
  have lt := (Nat.log2_lt (Nat.ne_of_gt (target_pos xs i))).mpr
    (Nat.lt_of_le_of_lt increase (sized xs j).1)
  change (target xs i).log2 < (target xs j).log2 + 1 at lt
  exact Nat.pow_dvd_pow _ (Nat.succ_le_succ (Nat.le_of_lt_succ lt))

theorem same_den {xs ys : List IDs} {n i : Nat}
    (eq : xs.take n = ys.take n) (hi : i < n) : den xs i = den ys i := by
  simp only [den,bits,target,LSM.arrived_eq eq hi]

theorem small_step (xs : List IDs) (q i : Nat) :
    5 * ((arrived xs i).length * error xs q i) + q/(i+2) ≤ q/(i+1) := by
  let a := 5 * ((arrived xs i).length * error xs q i)
  have le : a * (i+1) * (i+2) ≤ q := by
    calc
      _ = (10 * (arrived xs i).length * (i+1) * (i+2)) * (q / den xs i) := by
        unfold a error
        rw [show 10 = 5*2 from rfl]
        ac_rfl
      _ ≤ target xs i * (q / den xs i) := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left _ (Nat.le_succ _))))
      _ ≤ den xs i * (q / den xs i) := Nat.mul_le_mul_right _ (Nat.le_of_lt (sized xs i).1)
      _ ≤ q := Nat.mul_div_le _ _
  have share : a * (i+1) ≤ q/(i+2) := (Nat.le_div_iff_mul_le (by omega)).mpr le
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  rw [Nat.add_mul]
  have whole := Nat.div_mul_le_self q (i+2)
  rw [show i+2 = (i+1)+1 by rfl,Nat.mul_succ] at whole
  change a*(i+1)+q/(i+2)*(i+1) ≤ q
  rw [Nat.add_comm]
  exact Nat.le_trans (Nat.add_le_add_left share _) whole

theorem tail (xs : List IDs) (q i n : Nat) :
    5 * Fuse.debit xs (error xs q) i n ≤ q/(i+1) := by
  induction n generalizing i with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [Fuse.debit_succ,Nat.mul_add]
    exact Nat.le_trans (Nat.add_le_add_left (ih (i+1)) _) (small_step xs q i)

theorem room (xs : List IDs) (q : Nat) : Fuse.Room xs (error xs q) q := by
  simpa only [Nat.zero_add,Nat.div_one] using tail xs q 0 xs.length

#print axioms Ticket.Dyadic.sized
#print axioms Ticket.Dyadic.room
end Ticket.Dyadic
