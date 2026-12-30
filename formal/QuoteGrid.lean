import TSStream
import Compact

/-! A single finite quote at birth for each identifier. The scale used
by this reference implementation is bounded by a quadratic in the largest
identifier. Consecutive identifiers suffice. It can be raised at any time
without changing the preceding outputs. -/
namespace Ticket.Threshold.Once
open Machine Machine.Raw

def target (d x : Nat) := 2*d*(x+1)*(x+2)
def D (d x : Nat) := 2 ^ ((target d x).log2+1)
def largest : IDs → Nat
  | [] => 0
  | x::xs => max x (largest xs)
def Q (d : Nat) (xs : List IDs) := D d (largest xs.flatten)
def rounded (d : Nat) (obs : Nat → Nat) (q x : Nat) := (obs x+1)*(q/D d x)
def err (d q x : Nat) := 2*(q/D d x)
theorem den_pos (d x : Nat) : 0 < D d x := Nat.pow_pos (by decide)
def prices (d : Nat) (obs : Nat → Nat) : Cursor.Prices :=
  fun x => ⟨obs x + 1,D d x,den_pos d x⟩
def policy (d : Nat) (xs : List IDs) (obs : Nat → Nat) :=
  Cursor.stream xs (prices d obs)

theorem wide (d x : Nat) : target d x < D d x := Nat.lt_log2_self
theorem size {d : Nat} (hd : 0 < d) (x : Nat) : D d x ≤ 2*target d x := by
  have pos : 0 < target d x := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hd)
    (Nat.succ_pos _)) (Nat.succ_pos _)
  rw [D,Nat.pow_succ,Nat.mul_comm]
  exact Nat.mul_le_mul_left 2 (Nat.log2_self_le (Nat.ne_of_gt pos))

theorem above {x : Nat} {l : IDs} (mem : x ∈ l) : x ≤ largest l := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [largest]
    rcases List.mem_cons.mp mem with rfl|h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem divides {xs : List IDs} {x d : Nat} (hd : 0<d) (hx : x ∈ xs.flatten) :
    D d x ∣ Q d xs := by
  have larger := above hx
  have pos : 0 < target d x := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hd)
    (Nat.succ_pos _)) (Nat.succ_pos _)
  have grow : target d x ≤ target d (largest xs.flatten) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.succ_le_succ larger)) (Nat.add_le_add_right larger _)
  have lt := (Nat.log2_lt (Nat.ne_of_gt pos)).mpr
    (Nat.lt_of_le_of_lt grow (wide d (largest xs.flatten)))
  exact Nat.pow_dvd_pow _ (Nat.succ_le_succ (Nat.le_of_lt_succ lt))

theorem grid {d : Nat} (hd : 0 < d) (xs : List IDs) (u : valid xs) (obs : Nat → Nat) :
    Three xs (rounded d obs (Q d xs)) (Q d xs) (policy d xs obs) :=
  Cursor.three_at (w:=prices d obs) (den_pos _ _) u (fun _ hx => divides hd hx)

theorem causal {xs ys : List IDs} {obs data : Nat → Nat} {d n : Nat}
    (u : valid xs) (v : valid ys)
    (lh : n ≤ xs.length) (rh : n ≤ ys.length)
    (same : xs.take n = ys.take n)
    (seen : ∀ x ∈ (xs.take n).flatten, obs x = data x) :
    (policy d xs obs).take n = (policy d ys data).take n := by
  apply Cursor.causal u v lh rh same
  intro x hx
  simp only [prices,seen x hx]

theorem telescope (d q i : Nat) : d * err d q i + q/(i+2) ≤ q/(i+1) := by
  let a := d * err d q i
  have le : a * (i+1) * (i+2) ≤ q := by
    calc
      _ = target d i * (q / D d i) := by unfold a err target; ac_rfl
      _ ≤ D d i * (q / D d i) := Nat.mul_le_mul_right _ (Nat.le_of_lt (wide _ _))
      _ ≤ q := Nat.mul_div_le _ _
  have share : a * (i+1) ≤ q/(i+2) := (Nat.le_div_iff_mul_le (by omega)).mpr le
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  rw [Nat.add_mul]
  have whole := Nat.div_mul_le_self q (i+2)
  rw [show i+2 = (i+1)+1 by rfl,Nat.mul_succ] at whole
  change a*(i+1)+q/(i+2)*(i+1) ≤ q
  rw [Nat.add_comm]
  exact Nat.le_trans (Nat.add_le_add_left share _) whole

theorem segment (d q i n : Nat) :
    d * total (err d q) (List.range' i n) ≤ q/(i+1) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ,total_cons,Nat.mul_add]
    exact Nat.le_trans (Nat.add_le_add_left (ih (i+1)) _) (telescope d q i)

theorem reserve (d q : Nat) {f : IDs} (nd : f.Nodup) :
    d * total (err d q) f ≤ q := by
  let n := largest f+1
  have sub : f ⊆ List.range' 0 n := by
    intro x hx
    exact List.mem_range'.mpr ⟨x,Nat.lt_succ_of_le (above hx),by simp⟩
  have less : total (err d q) f ≤ total (err d q) (List.range' 0 n) :=
    LSM.support nd (fun _ h _ => ⟨sub h,Nat.le_refl _⟩)
  exact Nat.le_trans (Nat.mul_le_mul_left _ less) (by simpa using segment d q 0 n)

#print axioms size
#print axioms grid
#print axioms causal
#print axioms reserve
end Ticket.Threshold.Once
