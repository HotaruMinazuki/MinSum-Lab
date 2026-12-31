import WeightedWords

/-! A logarithmic lower bound in integers. Taking L=floor(log₂ m) and
r=ceil(log₂(2D)) avoids any real-valued separation axiom. -/
namespace Ticket.Staged.Code
open CoverCode

theorem linear (x t s : ℕ) (eq : t+s = x+1) :
    s*(x+1)^t ≤ (x+1)*x^t := by
  induction t generalizing s with
  | zero => simp; omega
  | succ t ih =>
    have prev := ih (s+1) (by omega)
    have l := Nat.mul_le_mul_right ((x+1)^t)
      (show s*(x+1) ≤ (s+1)*x by nlinarith)
    have r := Nat.mul_le_mul_right x prev
    rw [pow_succ,pow_succ]
    linarith only [l,r]

variable {x D r n L : ℕ}

theorem half (h : 2*D = x+1) : (x+1)^D ≤ 2*x^D := by
  have hD : 0 < D := by omega
  have l := linear x D D (by omega)
  rw [← h] at l
  rw [← h]
  apply Nat.le_of_mul_le_mul_left _ hD
  linarith only [l]

theorem blocks {a q : ℕ} (h : 2*D = x+1) (fits : a ≤ D*q) :
    (x+1)^a ≤ 2^q*x^a := by
  have p := Nat.pow_le_pow_left (half h) q
  rw [← pow_mul,mul_pow,← pow_mul] at p
  have more := Nat.pow_le_pow_left (Nat.le_succ x) (D*q-a)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (x+1)^(D*q-a) from Nat.pow_pos (by omega))
  rw [← pow_add,Nat.add_sub_of_le fits]
  refine p.trans ?_
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  calc
    x ^ (D*q) = x ^ a * x ^ (D*q-a) := by rw [← pow_add,Nat.add_sub_of_le fits]
    _ ≤ _ := Nat.mul_le_mul_left _ more

theorem unit_cost (p : Pattern) (len : p.length = n)
    (h : 2*D = x+1) (radix : x+1 ≤ 2^r) :
    (x+1)^n ≤ 2^(yes p / D + r*no p) * 2 * bias x p := by
  have pos : D > 0 := by omega
  have fit : yes p ≤ D*(yes p / D + 1) := by
    have u := Nat.div_add_mod (yes p) D
    have rem := Nat.mod_lt (yes p) pos
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have inc := Nat.mul_le_mul (blocks h fit) (Nat.pow_le_pow_left radix (no p))
  have l := Nat.mul_le_mul_left ((x+1)^(holes p)) inc
  rw [← len,shape,pow_add,pow_add]
  unfold bias
  rw [pow_add,← pow_mul] at l
  rw [pow_add]
  linarith only [l]

theorem charge (p : Pattern) (len : p.length = n) (L : ℕ)
    (h : 2*D = x+1) (radix : x+1 ≤ 2^r) :
    (L+1)*D*(x+1)^n ≤ (yes p+r*D*no p)*(x+1)^n + 2*D*2^L*bias x p := by
  let k := yes p / D + r*no p
  have small : k*D ≤ yes p+r*D*no p := by
    have h0 := Nat.div_mul_le_self (yes p) D
    unfold k
    linarith only [h0]
  have left := Nat.mul_le_mul_right ((x+1)^n) small
  by_cases cases : k ≤ L
  · have tangent : L+1 ≤ k + 2^(L-k) := by
      have : L-k < 2^(L-k) := Nat.lt_two_pow_self
      omega
    have right := Nat.mul_le_mul_right (D*(x+1)^n) tangent
    have tail : (x+1)^n ≤ 2^k * 2 * bias x p := unit_cost p len h radix
    have last := Nat.mul_le_mul_left (2^(L-k)*D) tail
    have prod : 2^(L-k)*2^k = (2:ℕ)^L := by
      rw [←pow_add,Nat.sub_add_cancel cases]
    have paired := congrArg (fun w => 2*D*w*bias x p) prod
    linarith only [left,right,last,paired]
  · have gt : L+1 ≤ k := by omega
    have upper := Nat.mul_le_mul_right (D*(x+1)^n) gt
    linarith only [upper,left,Nat.zero_le (2*D*2^L*bias x p)]

#print axioms half
#print axioms blocks
#print axioms unit_cost
#print axioms charge
end Ticket.Staged.Code
