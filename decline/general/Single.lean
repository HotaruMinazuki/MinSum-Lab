import Std

/-!
Single-file renewal. All time and cost coordinates have been multiplied
by a common denominator. κ=17/7, h=2/7, α=4/21, ε=1/256.
-/
namespace SingleRenewal

/-- The selected file of mass q is always at least as heavy as the
premerged prefix, and has enough mass for the residual wait. -/
theorem choice (a b q d e u : Nat)
    (cross : 2*(a+b)+7*d≥7*e)
    (rule : (q=a ∧ 7*u+2*a=7*e ∧ u≤d) ∨
            (q=max a b ∧ u=d ∧ 7*d+2*a≤7*e)) :
    a≤q ∧ u≤d ∧ 7*u+2*a≤7*e ∧ 7*(e-u)≤4*q := by
  have ha : a≤max a b := Nat.le_max_left _ _
  have hb : b≤max a b := Nat.le_max_right _ _
  omega

/-- Closing before a planned renewal spends only the original budget. -/
theorem interrupted (a bill e s u finish : Nat)
    (start : s≤finish) (endOK : finish≤u)
    (test : 7*u+2*a≤7*e) (cost : bill≤a) :
    2*(bill+2*(finish-s))≤7*(e-s) := by omega

/-- On actual renewal the remaining clock can be deducted in full. -/
theorem triggered (q a bill e s u : Nat)
    (start : s≤u) (deadline : u≤e)
    (selected : a≤q) (cost : bill≤a) :
    2*(bill+2*(u-s))+7*(e-u)≤7*(e-s)+2*q := by omega

/-- Empty-duty resets carry their clock but introduce no new service.
Both positive and empty carry cancel in the sum. -/
theorem telescope (W starts V V₀ M fee L : Nat)
    (issued : 21*starts≤21*(V+V₀)+4*W)
    (all_segments : 2*(fee+2*L)+7*(V+V₀)≤7*starts+2*M) :
    3*(fee+2*L)≤2*W+3*M := by omega

theorem conservation (W K B₀ P normal : Nat)
    (retired : normal+K≤W)
    (w : W≤B₀+P+normal)
    (pack : 17*P≤7*K) :
    K≤B₀+P ∧ 10*P≤7*B₀ := by omega

theorem compare (W P B B' R R' atomFees rent B₀ : Nat)
    (offline : B'≤B) (offread : R'≤R)
    (orders : W≤B₀+P+atomFees+rent)
    (checks : 7*atomFees≤17*B')
    (windows : 4*rent≤21*R') :
    28*W≤28*(B₀+P)+68*B+147*R := by omega

theorem cost (W P V M fee L B₀ paid reads : Nat)
    (mass : M≤W+P)
    (wait : 7*V≤4*M)
    (segments : 3*(fee+2*L)≤2*W+3*M)
    (bw : paid≤B₀+P+fee)
    (rr : 21*reads≤21*V+4*W+42*L) :
    7*(paid+reads)≤7*B₀+17*W+18*P := by omega

theorem smoothed (W P B₀ B R alg : Nat)
    (birth : B₀≤B)
    (packets : 10*P≤7*B₀)
    (cmp : 28*W≤28*(B₀+P)+68*B+147*R)
    (algfee : 7*alg≤7*B₀+17*W+18*P) :
    196*alg≤2514*B+2499*R := by omega

theorem guarantee (B raw R alg : Nat)
    (regularized : 256*B≤256*raw+R)
    (smooth : 196*alg≤2514*B+2499*R) :
    25088*alg≤321792*raw+321129*R ∧ 98*alg≤1257*(raw+R) := by omega

#print axioms choice
#print axioms interrupted
#print axioms triggered
#print axioms telescope
#print axioms conservation
#print axioms compare
#print axioms cost
#print axioms smoothed
#print axioms guarantee
end SingleRenewal
