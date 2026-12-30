import OracleScreen

/-! Local clock and ledger arguments for Suffix12. Time and money share
a common scale. The proof does not derive the ledgers from Python events. -/
namespace MinSum.Intervals

theorem single {a x y v : Nat} (prefixCost : a ≤ x) (light : 3*y ≤ x)
    (time : 3*v ≤ x+y) : 192*(a+v) ≤ 281*x := by omega

theorem pair {a x y v first w : Nat} (prefixCost : a ≤ x) (mass : w ≤ y)
    (heavy : x ≤ 3*y) (time : 3*v ≤ x+y) (extra : 16*first ≤ 3*w) :
    192*(a+v+(v+first)) ≤ 281*(x+y) := by omega

theorem interrupted {paid a d t : Nat} (cost : paid ≤ a) (early : a+3*t ≤ 3*d) :
    paid+3*t ≤ 3*d := by omega

theorem fired {paid a d t v : Nat} (cost : paid ≤ a) (time : t+v=d) :
    paid+3*t+3*v ≤ 3*d+a := by omega

/-- W,P count all issues at full nominal value. T is pool-time.
V0 is the unused wait after a ghost file is discarded. -/
theorem physical {x B₀ P F W V V₀ T L : Nat}
    (cost : 16*x ≤ 16*(B₀+P+F+V+3*T)+3*W)
    (time : 16*(F+3*T)+48*(V+V₀) ≤ 9*W+48*(V+V₀)+16*L)
    (issued : 192*(L+V+V₀) ≤ 281*(W+P)) :
    192*x ≤ 192*B₀+425*W+473*P := by omega

theorem stock {B₀ P K live : Nat} (cash : 5*P ≤ 2*K)
    (supply : live+K = B₀+P) : live ≤ B₀ ∧ 3*P ≤ 2*B₀ := by omega

theorem pay_old {f c budget : Nat} (choice : f ≤ budget ∨ 128*f ≤ 325*c) :
    128*f ≤ 325*c+128*budget := by omega

/-- In units of 1/q, r is s times the comparator's read cost, q=64s.
The integer x can be the ceiling of the scaled algorithm bill. -/
theorem coefficient {x B₀ P W Bc r J U : Nat}
    (bill : 192*x ≤ 192*B₀+425*W+473*P) (birth : B₀ ≤ Bc)
    (cash : 3*P ≤ 2*B₀) (activated : W ≤ B₀+P+J+U)
    (paid : 128*J ≤ 325*Bc+2*B₀) (service : 3*U ≤ 16*64*r) :
    73728*x ≤ 883741*Bc+55705600*r := by omega

theorem twelve {x Bc b r : Nat}
    (ledger : 73728*x ≤ 883741*Bc+55705600*r) (rounding : Bc ≤ b+r) :
    73728*x ≤ 883741*b+56589341*r ∧ x ≤ 12*(b+64*r) := by omega

#print axioms single
#print axioms pair
#print axioms physical
#print axioms stock
#print axioms coefficient
#print axioms twelve
end MinSum.Intervals
