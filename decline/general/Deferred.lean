import Std

/-!
Local arithmetic checks for LINEAR.md and FEW.md.
All variables have a common positive integer scaling. These propositions
do not encode the operational semantics or the service-window injection.
-/

namespace Deferred

theorem twoCuts (x z low high p q : Nat)
    (near : x < p) (far : q ≤ x+z)
    (separated : p+low≤q) (tiny : z<low)
    (_ordered : low≤high) : False := by omega

theorem threeSingle (a q r v : Nat)
    (front : a ≤ q)
    (branch : 4*v≤q ∨ (4*v≤q+r ∧ 4*r≤q)) :
    16*(a+v) ≤ 21*q := by omega

theorem threePair (a q r v u w : Nat)
    (front : a≤q) (skipped : 4*v≤q+r)
    (pair : q≤4*r) (mass : w≤r) (waits : 16*u=16*v+w) :
    16*(a+v+u) ≤ 21*(q+r) := by omega

theorem threeThreshold (L old now B K C p : Nat)
    (load : L≤old) (shrink : old≤now+K)
    (budget : 14*B+9*K<3*L) (cost : p≤C+B)
    (failed : L≤3*p) :
    2*L≤3*now ∧ 5*L≤42*C := by omega

theorem threeDistinct (L prim sec K P : Nat)
    (original : prim+P≤2*L+K) (fresh : sec≤P)
    (range : 9*K≤2*L) :
    9*(prim+sec)≤20*L := by omega

theorem threeBlock (L early late middle : Nat)
    (first : 9*early≤20*L) (last : 9*late≤20*L)
    (rent : 5*middle≤4*L) :
    45*(early+late+middle)≤236*L := by omega

theorem threePaid (B R G T H E Q : Nat)
    (giant : G≤64*B+80*R) (tail : T≤2*B)
    (ok : H≤3*B) (high : 5*E≤84*B)
    (groups : 45*Q≤236*(G+T+H+E)) :
    225*Q≤101244*B+94400*R := by omega

theorem threeFinal (B X R Q W A : Nat)
    (rounding : B≤X+R)
    (payment : 225*Q≤101244*B+94400*64*R)
    (renewal : W≤2*B+16*64*R+Q)
    (bill : 16*A≤53*B+26*W) :
    230400*A≤885323*192*X+165727969*64*R := by omega

theorem threeRound :
    885323<738*1200 ∧ 165727969<738*230400 := by decide

theorem markedGrowth (d d' m a b : Nat)
    (slack : 31*d≤10*(a+b)) (taken : 66*(a+b)≤89*m)
    (service : 75*d'=75*d+14*m) :
    15899*d≤11125*d' := by omega

theorem markedFactor : 148*11125^14≤15899^14 := by decide

theorem queryBudget (m marked hand rounds calls : Nat)
    (keep : marked≤32*(12*m)) (bills : hand≤marked)
    (loops : rounds≤hand+4*m) (grid : calls≤2*m+29*128*rounds) :
    calls≤1440258*m := by omega

theorem isolated (L K P T : Nat)
    (small : 8192*K≤L) (pack : 22*P≤9*K)
    (threshold : 8191*L≤8192*T) (positive : L>0) :
    P<T := by omega

theorem gridNear (L S current T : Nat)
    (upper : 8192*T+L≤8192*S)
    (lower : 8192*S≤8192*T+65*L)
    (stable : 8192*S≤8192*current+L) :
    T≤current ∧ 8192*S≤8192*T+65*L := by omega

theorem paidByPrice (L S T c p : Nat)
    (position : L≤S) (grid : 8192*S≤8192*T+65*L)
    (failure : 9*T≤22*p)
    (extension : 8192*p≤8192*c+L) :
    73121*S≤180224*c := by omega

theorem priceOfLayer (L T c p : Nat)
    (grid : 8191*L≤8192*T) (failure : 9*T≤22*p)
    (extension : 8192*p≤8192*c+L) :
    73697*L≤180224*c := by omega

theorem cheapRemainder (L S now T K residual gone : Nat)
    (grid : 8192*S≤8192*T+65*L)
    (stable : 8192*now≤8192*S+L)
    (chosen : T≤K) (left : residual+K≤now)
    (past : 8192*gone≤L) :
    8192*(residual+gone)≤67*L := by omega

theorem massive (L S now gone : Nat)
    (position : S≤2*L) (stable : 8192*now≤8192*S+L)
    (past : 8192*gone≤L) :
    4096*(now+gone)≤8193*L := by omega

theorem allEligible (B K W Q pending retired terminal cheap giant : Nat)
    (parts : Q≤pending+retired+terminal+cheap+giant)
    (price : 73121*pending≤180224*B)
    (high : 73697*retired≤44*B)
    (last : 4096*terminal≤B)
    (low : 8191*cheap≤134*K)
    (jump : 33554432*giant≤8193*(B+K+W))
    (quantity : 13*K≤22*B) :
    100000*Q≤249393*B+25*W := by omega

theorem finalBound (B X R W P Q F A : Nat)
    (rounded : B≤X+R) (pack : 13*P≤9*B)
    (invoices : 100000*Q≤249393*B+25*W)
    (marked : 148*F≤W)
    (stock : 14*W≤14*(B+P+Q+F)+75*256*R)
    (assets : 127875*A≤127875*B+281367*W+311375*P) :
    1000*A≤11962*X+11918*256*R := by omega

theorem noisyThree (B X R Q W A : Nat)
    (rounding : B≤X+2*R)
    (payment : 225*Q≤101244*B+94400*64*R)
    (renewal : W≤2*B+16*64*R+Q)
    (bill : 16*A≤53*B+26*W) :
    230400*A≤885323*192*X+168383938*64*R := by omega

theorem markedMeasured : 1250*11125^20≤15899^20 := by decide

theorem noisyFew (B X R W P Q F A : Nat)
    (rounded : B≤X+4*R) (pack : 13*P≤9*B)
    (invoices : 100000*Q≤249393*B+25*W)
    (marked : 1250*F≤W)
    (stock : 14*W≤14*(B+P+Q+F)+75*256*R)
    (assets : 127875*A≤127875*B+281367*W+311375*P) :
    1000*A≤11907*X+11986*256*R := by omega

theorem measuredCalls (m marked hand rounds calls : Nat)
    (keep : marked≤44*(12*m)) (bills : hand≤marked)
    (loops : rounds≤hand+4*m) (grid : calls≤2*m+29*128*rounds) :
    calls≤1974786*m := by omega

#print axioms twoCuts
#print axioms threeSingle
#print axioms threePair
#print axioms threeThreshold
#print axioms threeDistinct
#print axioms threeBlock
#print axioms threePaid
#print axioms threeFinal
#print axioms threeRound
#print axioms markedGrowth
#print axioms markedFactor
#print axioms queryBudget
#print axioms isolated
#print axioms gridNear
#print axioms paidByPrice
#print axioms priceOfLayer
#print axioms cheapRemainder
#print axioms massive
#print axioms allEligible
#print axioms finalBound
#print axioms noisyThree
#print axioms markedMeasured
#print axioms noisyFew
#print axioms measuredCalls
end Deferred
