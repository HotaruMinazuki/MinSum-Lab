import Std

/-!
Local integer inequalities used in REPRESENTATIVE.md. Age order on an
actual file, chronological payment and the service windows are treated
in the accompanying proof.
-/
namespace RepresentativeChecks

theorem olderSurvives (cut oldest living : Nat)
    (older : oldest ≤ living) (survives : living < cut) :
    oldest < cut := by omega

theorem gridCovers :
    33^23 ≥ 2*32^23 ∧ 33^22 < 2*32^22 := by decide

theorem supported (L S current T : Nat)
    (load : 2048*S ≤ 2048*current+L)
    (grid : 2048*T+L ≤ 2048*S)
    (low : 2048*L ≤ 2048*T+L) :
    T ≤ current ∧ 2047*L ≤ 2048*T := by omega

theorem singleForbidden (L T K p : Nat)
    (minimum : 2047*L ≤ 2048*T)
    (progress : 2048*K < L)
    (smaller : 22*p ≤ 9*K) :
    p < T := by omega

theorem neighbor (T picked older quote : Nat)
    (selected : T ≤ picked) (next : picked < older)
    (rejected : 9*older ≤ 22*quote) :
    9*T ≤ 22*quote := by omega

theorem compareCost (L S test quote old : Nat)
    (level : L ≤ S)
    (grid : 2048*32*S ≤ 33*(2048*test+L))
    (demand : 9*test ≤ 22*quote)
    (price : 2048*quote ≤ 2048*old+L) :
    196267*S ≤ 495616*old := by omega

theorem directCost (L S current quote old : Nat)
    (level : L ≤ S)
    (load : 2048*S ≤ 2048*current+L)
    (demand : 9*current ≤ 22*quote)
    (price : 2048*quote ≤ 2048*old+L) :
    196267*S ≤ 495616*old := by omega

theorem giant (L S current : Nat)
    (level : S < 2*L)
    (growth : 2048*current ≤ 2048*S+L) :
    2048*current ≤ 4097*L := by omega

theorem giantSum (B K scale mass : Nat)
    (bounds : 1024*scale ≤ 2*(B+K))
    (giants : 2048*mass ≤ 4097*scale) :
    1048576*mass ≤ 4097*(B+K) := by omega

theorem billed (B K high low : Nat)
    (stock : 13*K ≤ 22*B)
    (prices : 196267*high ≤ 495616*B)
    (giants : 1048576*low ≤ 4097*(B+K)) :
    100000*(high+low) ≤ 253574*B := by omega

theorem coefficient (B X R W P Q F A : Nat)
    (rounded : B ≤ X+4*R)
    (pack : 13*P ≤ 9*B)
    (invoices : 100000*Q ≤ 253574*B)
    (marked : 1250*F ≤ W)
    (stock : 14*W ≤ 14*(B+P+Q+F)+75*256*R)
    (assets : 127875*A ≤ 127875*B+281367*W+311375*P) :
    1000*A ≤ 11997*X+11985*256*R := by omega

theorem weakWindow (k b z L : Nat)
    (weak : k < b) (step : z = b+k)
    (checked : z < 1024*L) :
    b < 1024*L ∧ 4096*z < 8192*b := by omega

theorem strongWindow (k b z L : Nat)
    (strong : k ≥ b) (step : z = b+k)
    (useful : k < 2*L) :
    z < 4*L := by omega

theorem powers :
    8192*1024 = 2^23 ∧ 4096*4 = 2^14 := by decide

theorem callCount (m direct adjacent rounds grid calls : Nat)
    (marks : direct ≤ 12*44*m)
    (progress : rounds ≤ 2*m)
    (cut : adjacent ≤ 5*m)
    (rechecks : grid ≤ 23*(24*m+15*rounds))
    (all : calls ≤ direct+adjacent+grid+2*m) :
    calls ≤ 1777*m := by omega

#print axioms olderSurvives
#print axioms gridCovers
#print axioms supported
#print axioms singleForbidden
#print axioms neighbor
#print axioms compareCost
#print axioms directCost
#print axioms giant
#print axioms giantSum
#print axioms billed
#print axioms coefficient
#print axioms weakWindow
#print axioms strongWindow
#print axioms powers
#print axioms callCount
end RepresentativeChecks
