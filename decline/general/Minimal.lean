import Std

/-!
Integer-scaled local obligations for ONE.md and TWO.md.
The order and uniqueness of the billing assignments are proved in prose.
-/
namespace MinimumQueries

theorem missed (L b y K p : Nat)
    (small : 18*b<L)
    (branch : (3*y≥L ∧ K=0 ∧ p=0) ∨
               (3*K≥2*L ∧ p=y)) :
    12*b+p≤2*y+K := by omega

theorem births (B B₀ lost K P : Nat)
    (covers : B₀≤B+lost)
    (conservation : K≤B₀+P)
    (failures : 12*lost+P≤2*B+K) :
    11*B₀≤14*B := by omega

theorem fallback (L i full b : Nat)
    (choice : b=min i full)
    (medium : L≤18*i)
    (failed : L≤3*full) :
    L≤18*b := by omega

theorem twoPayment (B B₀ R Q A W : Nat)
    (buys : 11*B₀≤14*B)
    (groups : 225*Q≤236*(345*B₀+174*B+400*R))
    (active : W≤2*B₀+16*R+Q)
    (physical : 16*A≤53*B₀+26*W) :
    1800*A≤1895997*B+1274000*R := by omega

theorem twoExact (B X R A : Nat)
    (upper : B≤X+R)
    (bill : 1800*A≤1895997*B+1274000*64*R) :
    115200*A≤192*631999*X+83431997*64*R := by omega

theorem twoObserved (B X R A : Nat)
    (upper : B≤X+2*R)
    (bill : 1800*A≤1895997*B+1274000*64*R) :
    57600*A≤96*631999*X+42663997*64*R := by omega

theorem continueEpoch (M J p new : Nat)
    (ok : 19*(J+p)<M) (cap : new≤p) :
    19*(J+new)<M := by omega

theorem compareSuffix (L p fresh old extra : Nat)
    (failed : L≤3*p)
    (extension : p≤old+fresh+extra)
    (window : 14*extra≤3*L) :
    5*L≤42*(old+fresh) := by omega

theorem resetStep (M J p S b : Nat)
    (trigger : M≤19*(J+p))
    (cost : p≤J+b) (born : J+b≤S) :
    M≤38*S := by omega

theorem accountReset (M N J S : Nat)
    (limit : 19*J≤M)
    (scenarios : N≤S ∨ (J≤S ∧ M≤38*S ∧ N≤M+S)) :
    16821137*J+908123*N≤885323*M+18595660*S := by omega

theorem localInvoice (B R J V Q W A : Nat)
    (groups : 225*Q≤236*(429*J+84*B+400*R))
    (active : W≤2*J+16*R+Q)
    (physical : 16*A≤16*V+53*J+26*W+32*R) :
    3600*A≤3600*V+2655969*J+515424*B+2555200*R := by omega

theorem globalInvoice (B R J V A : Nat)
    (phase : 22800*V+16821137*J≤18595660*B)
    (localBill : 3600*A≤3600*V+2655969*J+515424*B+2555200*R) :
    17100*A≤16395009*B+12137200*R := by omega

theorem exact (B X R A : Nat)
    (upper : B≤X+R)
    (bill : 17100*A≤16395009*B+12137200*64*R) :
    1094400*A≤192*5465003*X+793175809*64*R := by omega

theorem observed (B X R A : Nat)
    (upper : B≤X+2*R)
    (bill : 17100*A≤16395009*B+12137200*64*R) :
    547200*A≤96*5465003*X+404785409*64*R := by omega

#print axioms missed
#print axioms births
#print axioms fallback
#print axioms twoPayment
#print axioms twoExact
#print axioms twoObserved
#print axioms continueEpoch
#print axioms compareSuffix
#print axioms resetStep
#print axioms accountReset
#print axioms localInvoice
#print axioms globalInvoice
#print axioms exact
#print axioms observed
end MinimumQueries
