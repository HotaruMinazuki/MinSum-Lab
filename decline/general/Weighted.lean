import Std

/-!
Birth-weighted screen with λ=13/8, κ=19/9, h=2/5, α=5/26.
All quantities are integers after clearing a common denominator.
Clock.lean supplies the parameter-independent auxiliary lemmas.
-/
namespace BirthWeighted

theorem segment (s finish latest e m T bill : Nat)
    (start : s≤finish)
    (budget : 2*T+5*s=5*e)
    (test : 5*latest+2*m≤5*e)
    (alarm : latest ≤ finish → 5*finish+2*m≤5*e)
    (charge : bill ≤ m) :
    bill+2*(finish-s) ≤ T ∧ 2*m+5*(finish-s) ≤ 2*T := by
  by_cases h : latest ≤ finish
  · have := alarm h
    omega
  · omega

theorem screen (q before after price : Nat)
    (new_content : q≤price)
    (subset : after≤before)
    (either : 117*q+72*before ≤ 152*price ∨ after=0) :
    117*q+72*after ≤ 152*price := by omega

theorem nonempty (q before price : Nat)
    (new_content : q≤price) (fail : 117*q+72*before > 152*price) :
    before>0 := by omega

theorem conservation (W K C B₀ P normal : Nat)
    (retired : normal+K≤W)
    (w : W+C≤B₀+P+normal)
    (pack : 152*P≤72*K+117*C) :
    K+C≤B₀+P ∧ 80*P≤72*B₀+45*C := by omega

theorem compare (W C P B B' R R' G grouped rent B₀ : Nat)
    (offline : B'≤2*B) (offread : R'≤R)
    (orders : W+C≤B₀+P+grouped+rent)
    (checks : 117*B₀+72*grouped≤152*B')
    (windows : 5*rent+26*G≤26*R') :
    360*(W+C)+225*B₀+1872*G≤360*P+1520*B+1872*R := by omega

theorem cost (W P V M₀ charged L ordinary bad G paid reads : Nat)
    (mass : 5*V + 2*M₀ ≤ 2*(W+P))
    (durations : 26*ordinary≤26*V+5*W)
    (segments : 52*(charged+2*L)≤130*V+25*W+52*M₀)
    (grace : 5*bad≤2*M₀)
    (bw : paid ≤ W+P+charged)
    (rr : reads ≤ ordinary+2*L+bad+G) :
    260*(paid+reads) ≤ 799*W+624*P+260*G := by omega

theorem weighted (W C P B₀ B R G alg : Nat)
    (included : C≤B₀) (birth : B₀≤B)
    (packets : 80*P≤72*B₀+45*C)
    (cmp : 360*(W+C)+225*B₀+1872*G≤360*P+1520*B+1872*R)
    (algfee : 260*alg ≤ 799*W+624*P+260*G) :
    187200*alg ≤ 2992549*B+2991456*R := by omega

theorem rounded (B R alg : Nat)
    (bounds : 187200*alg ≤ 2992549*B+2991456*R) :
    500*alg ≤ 7993*(B+R) := by omega

#print axioms segment
#print axioms screen
#print axioms nonempty
#print axioms conservation
#print axioms compare
#print axioms cost
#print axioms weighted
#print axioms rounded
end BirthWeighted
