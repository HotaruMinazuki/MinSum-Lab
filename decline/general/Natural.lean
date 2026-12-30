import Std

/-!
Exact zero archive, no perturbation.
κ=22/9, h=10/31, α=14/75, ρ=23/66.
All quantities use a common integer scaling.
-/
namespace ExactArchive

theorem solo (a q r v : Nat)
    (prefixBound : a≤q)
    (branch : 31*v≤10*q ∨ (31*v≤10*(q+r) ∧ 66*r≤23*q)) :
    1023*(a+v)≤1468*q := by omega

theorem pair (a q r v second fresh : Nat)
    (prefixBound : a≤q)
    (skipped : 31*v≤10*(q+r))
    (ratio : 23*q≤66*r)
    (actual : fresh≤r)
    (renew : 75*second=75*v+14*fresh) :
    1023*(a+v+second)≤1468*(q+r) := by omega

theorem interrupted (a bill e s u finish : Nat)
    (start : s≤finish) (endOK : finish≤u)
    (test : 31*u+10*a≤31*e) (cost : bill≤a) :
    10*(bill+3*(finish-s))≤31*(e-s) := by omega

theorem triggered (a bill e s u : Nat)
    (start : s≤u) (deadline : u≤e)
    (cost : bill≤a) :
    10*(bill+3*(u-s))+31*(e-u)≤31*(e-s)+10*a := by omega

theorem telescope (W starts V V₀ matched fee L : Nat)
    (issued : 75*starts≤75*(V+V₀)+14*W)
    (all_segments : 10*(fee+3*L)+31*(V+V₀)≤31*starts+10*matched) :
    375*(fee+3*L)≤217*W+375*matched := by omega

theorem slots (active pools files archive idle : Nat)
    (mature : files≤active+2*pools)
    (one : archive≤1)
    (vacant : pools=0 → archive≤idle) :
    files+archive≤active+3*pools+idle := by
  by_cases h : pools=0
  · have := vacant h
    omega
  · omega

theorem conservation (W K B₀ P normal : Nat)
    (retired : normal+K≤W)
    (w : W≤B₀+P+normal)
    (pack : 22*P≤9*K) :
    K≤B₀+P ∧ 13*P≤9*B₀ := by omega

theorem compare (W P B B' R R' G atomFees rent B₀ : Nat)
    (offline : B'≤B) (offread : R'≤R)
    (orders : W≤B₀+P+atomFees+rent)
    (checks : 9*atomFees≤22*B')
    (windows : 14*rent+75*G≤75*R') :
    126*W+675*G≤126*(B₀+P)+308*B+675*R := by omega

theorem cost (W P V V₀ M matched fee L B₀ paid reads G : Nat)
    (mass : M≤W+P)
    (pairing : 1023*(matched+V+V₀)≤1468*M)
    (segments : 375*(fee+3*L)≤217*W+375*matched)
    (bw : paid≤B₀+P+fee)
    (rr : 75*reads≤75*V+14*W+225*L+75*G) :
    127875*(paid+reads)≤127875*(B₀+G)+281367*W+311375*P := by omega

theorem guarantee (W P B₀ B R alg G : Nat)
    (birth : B₀≤B)
    (packets : 13*P≤9*B₀)
    (cmp : 126*W+675*G≤126*(B₀+P)+308*B+675*R)
    (algfee : 127875*alg≤127875*(B₀+G)+281367*W+311375*P) :
    7757750*alg≤91448196*B+91444275*R ∧
    554125*alg≤6532014*(B+R) := by omega

theorem rounded : 6532014*250<2947*554125 := by decide

#print axioms solo
#print axioms pair
#print axioms interrupted
#print axioms triggered
#print axioms telescope
#print axioms slots
#print axioms conservation
#print axioms compare
#print axioms cost
#print axioms guarantee
#print axioms rounded
end ExactArchive
