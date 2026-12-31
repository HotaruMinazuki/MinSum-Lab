import WindowMass

/-! Time-summed overhead on every finite prefix and payload accounting for
the staged and the current-head strategies. -/
namespace Ticket.Staged
open Finset

variable {J : Type}

/-- Waiting is billed on actual prefix frames. No final drain is assumed. -/
theorem delay {jobs : Finset J} {frames : Finset ℕ}
    {start width degree : J → ℕ} {actual target : ℕ → ℕ}
    (localBound : ∀ t ∈ frames, actual t ≤ target t +
      ∑ j ∈ jobs, if start j ≤ t ∧ t < start j + width j then degree j else 0) :
    ∑ t ∈ frames, actual t ≤ (∑ t ∈ frames, target t) +
      ∑ j ∈ jobs, width j * degree j := by
  have summed := Finset.sum_le_sum localBound
  rw [sum_add_distrib,sum_comm (s := frames) (t := jobs)] at summed
  refine summed.trans (Nat.add_le_add_left ?_ _)
  apply Finset.sum_le_sum
  intro j _
  rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.cast_id]
  apply Nat.mul_le_mul_right
  have sub : (frames.filter (fun t => start j ≤ t ∧ t < start j + width j)) ⊆
      Ico (start j) (start j + width j) :=
    fun _ h => mem_Ico.mpr (mem_filter.mp h).2
  simpa using Finset.card_le_card sub

/-- Prefix masses along the recursion of a weighted median. -/
inductive Halves : ℕ → List ℕ → Prop where
  | none (p) : Halves p []
  | node {p child xs} : 2 * child < p → Halves child xs → Halves p (p :: xs)

theorem geometric {p : ℕ} {xs : List ℕ} (rule : Halves p xs) :
    xs.sum ≤ 2*p := by
  induction rule with
  | none => simp
  | node h _ ih => rw [List.sum_cons]; omega

theorem median {r q x p : ℕ} (d : q ≤ x) (suffix : r*x ≤ p) :
    2*q*r ≤ 2*p := by
  have h := Nat.mul_le_mul_left r d
  linarith only [suffix,h]

variable {B R N W S H k h mid extra output probes : ℕ}

/-- E = actual transfer plus probe cost, including partially built runs.
The guarantee is written without division in the ordered semiring. -/
theorem staged_bill {E : ℕ} (hpos : 1 ≤ h) (kpos : 1 ≤ k)
    (charges : W ≤ B+R) (issued : S+2*N ≤ 4*W)
    (more : h*mid ≤ 3*S) (wait : k*extra ≤ 4*S)
    (copied : output ≤ S+mid) (reads : probes ≤ W+extra)
    (actual : E ≤ N+2*output+probes) :
    h*k*E ≤ (9*h*k+24*k+16*h)*(B+R) := by
  have h0 := Nat.mul_le_mul_left (h*k) charges
  have h1 := Nat.mul_le_mul_left (h*k) issued
  have h2 := Nat.mul_le_mul_left k more
  have h3 := Nat.mul_le_mul_left h wait
  have h4 := Nat.mul_le_mul_left (h*k) copied
  have h5 := Nat.mul_le_mul_left (h*k) reads
  have h6 := Nat.mul_le_mul_left (h*k) actual
  have h7 := Nat.mul_le_mul_left k (show S ≤ 4*(B+R) by omega)
  have h8 := Nat.mul_le_mul_left h (show S ≤ 4*(B+R) by omega)
  have pos := Nat.mul_le_mul hpos kpos
  have hn := Nat.mul_le_mul_right N pos
  linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,hn,Nat.zero_le N]

theorem forty_nine {E : ℕ} (charges : W ≤ B+R) (issued : S+2*N ≤ 4*W)
    (more : mid ≤ 3*S) (wait : extra ≤ 4*S)
    (copied : output ≤ S+mid) (reads : probes ≤ W+extra)
    (actual : E ≤ N+2*output+probes) :
    E ≤ 49*(B+R) := by
  simpa using staged_bill (h := 1) (k := 1) le_rfl le_rfl charges issued
    (mid := mid) (extra := extra) (by simpa using more)
    (by simpa using wait) copied reads actual

theorem bucket_bill {E roots plans gc : ℕ}
    (rootsPaid : roots ≤ 4*W+N) (half : plans ≤ 2*roots)
    (wait : extra ≤ 2*plans) (moves : output ≤ plans)
    (reads : probes ≤ W+extra) (reclaim : gc ≤ N)
    (actual : E ≤ N+2*(output+gc)+probes) :
    E ≤ 11*N+33*W := by omega

theorem forty_four {E : ℕ} (birth : N ≤ B) (credit : W ≤ B+R)
    (cost : E ≤ 11*N+33*W) : E ≤ 44*(B+R) := by omega

theorem sixty_nine {E : ℕ} (birth : N ≤ B) (credit : W ≤ B+2*R)
    (cost : E ≤ 11*N+33*W+3*R) : E ≤ 69*(B+R) := by omega

#print axioms delay
#print axioms geometric
#print axioms median
#print axioms staged_bill
#print axioms forty_nine
#print axioms bucket_bill
#print axioms forty_four
#print axioms sixty_nine
end Ticket.Staged
