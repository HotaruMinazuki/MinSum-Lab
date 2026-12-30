import Std

/-!
The atomwise current-price screen charges a stronger birth reservation
whenever a cancellation occurs. Constants:
κ = 9/4, λ = 27/14, h = 5/12, α = 1/5.
-/
namespace PerAtom

theorem canceled_screen (q before after price packet removed : Nat)
    (new_content : q≤price)
    (packet_contains_fresh : q≤packet)
    (violation : 54*q+28*removed>63*packet)
    (direction : (54*q+28*before≤63*price ∧ after+removed=before) ∨ after=0) :
    28*removed>9*q ∧ 63*q+28*after≤63*price := by omega

theorem segment (s finish latest e m T bill : Nat)
    (start : s≤finish)
    (budget : 5*T+12*s=12*e)
    (test : 12*latest+5*m≤12*e)
    (alarm : latest ≤ finish → 12*finish+5*m≤12*e)
    (charge : bill ≤ m) :
    bill+2*(finish-s) ≤ T ∧ 5*m+12*(finish-s) ≤ 5*T := by
  by_cases h : latest ≤ finish
  · have := alarm h
    omega
  · omega

theorem conservation (W K C B₀ P normal : Nat)
    (retired : normal+K≤W)
    (w : W+C≤B₀+P+normal)
    (pack : 63*P≤28*K+54*C) :
    K+C≤B₀+P ∧ 35*P≤28*B₀+26*C := by omega

theorem compare (W C P B B' R R' G atomFees rent B₀ : Nat)
    (offline : B'≤2*B) (offread : R'≤R)
    (orders : W+C≤B₀+P+atomFees+rent)
    (checks : 54*B₀+9*C+28*atomFees≤63*B')
    (windows : rent+5*G≤5*R') :
    28*W+37*C+26*B₀+140*G≤28*P+126*B+140*R := by omega

theorem cost (W P V M₀ charged L ordinary bad G paid reads : Nat)
    (mass : 12*V + 5*M₀ ≤ 5*(W+P))
    (durations : 5*ordinary≤5*V+W)
    (segments : 25*(charged+2*L)≤60*V+12*W+25*M₀)
    (grace : 12*bad≤5*M₀)
    (bw : paid ≤ W+P+charged)
    (rr : reads ≤ ordinary+2*L+bad+G) :
    300*(paid+reads) ≤ 929*W+725*P+300*G := by omega

theorem atomwise (W C P B₀ B R G alg : Nat)
    (included : C≤B₀) (birth : B₀≤B)
    (packets : 35*P≤28*B₀+26*C)
    (cmp : 28*W+37*C+26*B₀+140*G≤28*P+126*B+140*R)
    (algfee : 300*alg ≤ 929*W+725*P+300*G) :
    42000*alg ≤ 649899*B+650300*R := by omega

theorem rounded (B R alg : Nat)
    (bounds : 42000*alg ≤ 649899*B+650300*R) :
    60*alg ≤ 929*(B+R) := by omega

#print axioms canceled_screen
#print axioms segment
#print axioms conservation
#print axioms compare
#print axioms cost
#print axioms atomwise
#print axioms rounded
end PerAtom
