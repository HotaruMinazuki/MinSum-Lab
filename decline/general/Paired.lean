import Std

/-!
Two single-file renewals in immediate succession.
κ=17/7, h=1/3, α=3/16, threshold=5/14, ε=1/256.
Cost, nominal mass and time are scaled by a common denominator.
-/
namespace PairedRenewal

theorem solo (a q r v : Nat)
    (prefixBound : a≤q)
    (branch : 3*v≤q ∨ (3*v≤q+r ∧ 14*r≤5*q)) :
    912*(a+v)≤1325*q := by omega

theorem pair (a q r v second fresh : Nat)
    (prefixBound : a≤q)
    (skipped : 3*v≤q+r)
    (ratio : 5*q≤14*r)
    (actual : fresh≤r)
    (renew : 16*second=16*v+3*fresh) :
    912*(a+v+second)≤1325*(q+r) := by omega

theorem interrupted (a bill e s u finish : Nat)
    (start : s≤finish) (endOK : finish≤u)
    (test : 3*u+a≤3*e) (cost : bill≤a) :
    bill+2*(finish-s)≤3*(e-s) := by omega

theorem triggered (a bill e s u : Nat)
    (start : s≤u) (deadline : u≤e)
    (cost : bill≤a) :
    bill+2*(u-s)+3*(e-u)≤3*(e-s)+a := by omega

theorem telescope (W starts V V₀ matched fee L : Nat)
    (issued : 16*starts≤16*(V+V₀)+3*W)
    (all_segments : fee+2*L+3*(V+V₀)≤3*starts+matched) :
    16*(fee+2*L)≤9*W+16*matched := by omega

theorem conservation (W K B₀ P normal : Nat)
    (retired : normal+K≤W)
    (w : W≤B₀+P+normal)
    (pack : 17*P≤7*K) :
    K≤B₀+P ∧ 10*P≤7*B₀ := by omega

theorem compare (W P B B' R R' atomFees rent B₀ : Nat)
    (offline : B'≤B) (offread : R'≤R)
    (orders : W≤B₀+P+atomFees+rent)
    (checks : 7*atomFees≤17*B')
    (windows : 3*rent≤16*R') :
    21*W≤21*(B₀+P)+51*B+112*R := by omega

theorem cost (W P V V₀ M matched fee L B₀ paid reads : Nat)
    (mass : M≤W+P)
    (pairing : 912*(matched+V+V₀)≤1325*M)
    (segments : 16*(fee+2*L)≤9*W+16*matched)
    (bw : paid≤B₀+P+fee)
    (rr : 16*reads≤16*V+3*W+32*L) :
    912*(paid+reads)≤912*B₀+2009*W+2237*P := by omega

theorem smoothed (W P B₀ B R alg : Nat)
    (birth : B₀≤B)
    (packets : 10*P≤7*B₀)
    (cmp : 21*W≤21*(B₀+P)+51*B+112*R)
    (algfee : 912*alg≤912*B₀+2009*W+2237*P) :
    13680*alg≤161583*B+160720*R := by omega

theorem guarantee (B raw R alg : Nat)
    (regularized : 256*B≤256*raw+R)
    (smooth : 13680*alg≤161583*B+160720*R) :
    3502080*alg≤41365248*raw+41305903*R ∧
    4560*alg≤53861*(raw+R) := by omega

#print axioms solo
#print axioms pair
#print axioms interrupted
#print axioms triggered
#print axioms telescope
#print axioms conservation
#print axioms compare
#print axioms cost
#print axioms smoothed
#print axioms guarantee
end PairedRenewal
