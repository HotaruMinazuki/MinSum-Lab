import BiasedCost

/-! Peak transfer lower bound for unrestricted component histories.
True bits count earlier visible components. False bits count occurrences of
the arriving row. A paid occurrence cannot be revived without repayment. -/
namespace Ticket.Staged.Code
open CoverCode

variable {x D r n L : ℕ}

theorem add_charges (ps : List Pattern) (same : ∀ p ∈ ps, p.length = n)
    (h : 2*D = x+1) (radix : x+1 ≤ 2^r) (L : ℕ) :
    (L+1)*D*ps.length*(x+1)^n ≤ (total ps yes + r*D*total ps no)*(x+1)^n +
      2*D*2^L*total ps (bias x) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have one := charge p (same p (by simp)) L h radix
    have rest := ih (fun a ha => same a (by simp [ha]))
    rw [List.length_cons,total_cons,total_cons,total_cons]
    linarith only [one,rest]

theorem uncertainty (ps : List Pattern) (same : ∀ p ∈ ps, p.length = n)
    (sep : ps.Pairwise separates) (pos : 0 < D) (radix : 2*D ≤ 2^r)
    (many : 2^L ≤ ps.length) :
    D*ps.length*L ≤ total ps yes + r*D*total ps no + D*ps.length := by
  let v := 2*D-1
  have eq : 2*D = v+1 := by dsimp [v]; omega
  have bound := add_charges ps same eq (show v+1 ≤ 2^r by omega) L
  have code := biased_kraft v n ps same sep
  have error := Nat.mul_le_mul_left (2*D) (Nat.mul_le_mul many code)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (v+1)^n from Nat.pow_pos (by omega))
  linarith only [bound,error]

theorem force_writes {A J m : ℕ} (pos : 0 < D)
    (length : 2 ≤ L) (limit : 4*A ≤ D*m*L)
    (lower : D*m*L ≤ A + r*D*J + D*m) :
    m*L ≤ 4*r*J := by
  have hm := Nat.mul_le_mul_left (D*m) length
  apply Nat.le_of_mul_le_mul_left _ pos
  linarith only [hm,limit,lower]

theorem peak (ps : List Pattern) (same : ∀ p ∈ ps, p.length = n)
    (sep : ps.Pairwise separates) (pos : 0 < D) (radix : 2*D ≤ 2^r)
    (many : 2^L ≤ ps.length) (length : 2 ≤ L)
    (queries : 4*total ps yes ≤ D*ps.length*L) {B stepsize : ℕ}
    (paid : B*total ps no ≤ stepsize*ps.length) :
    B*L ≤ 4*r*stepsize := by
  have req := force_writes pos length queries (uncertainty ps same sep pos radix many)
  have left := Nat.mul_le_mul_left B req
  have right := Nat.mul_le_mul_left (4*r) paid
  have nonempty := Nat.lt_of_lt_of_le (show 0 < 2^L from Nat.pow_pos (by decide)) many
  apply Nat.le_of_mul_le_mul_right _ nonempty
  linarith only [left,right]

#print axioms add_charges
#print axioms uncertainty
#print axioms force_writes
#print axioms peak
end Ticket.Staged.Code
