import Std

/-!
Local proof obligations for BLIND.md. All time and price inequalities can
be scaled by a common positive integer. The correspondence of lists of
files, commitments and the billing assignments is proved in the text.
-/
namespace BlindQueries

theorem lifetimeNotReused (s startRight timeRight born finish : Nat)
    (earlier : born ≤ s) (later : startRight ≤ born)
    (payer : startRight > s ∨ finish+1 < timeRight)
    (alive : timeRight ≤ finish+1) : False := by omega

theorem concurrentDistinct (s startRight born : Nat)
    (issued : born ≤ s) (touch : startRight ≤ born)
    (notOverlapped : startRight > s) : False := by omega

theorem stockStep (old issued oldK p k new : Nat)
    (before : old + oldK = issued)
    (after : new + k = old + p) :
    new + (oldK+k) = issued + p ∧ oldK+k ≤ issued+p := by omega

theorem suffixStep (v v' k p : Nat)
    (hit : p < k) (branch : v' + k = v + p ∨ (v' ≤ v ∧ v ≤ v'+k)) :
    v' ≤ v ∧ v ≤ v'+k := by omega

theorem earlyPayment (L waiting quote cancel : Nat)
    (unblocked : 32*waiting < 5*L)
    (choice : 5*quote ≥ 4*L ∨ 5*cancel ≥ 4*L) :
    128*waiting ≤ 25*(quote+cancel) := by omega

theorem earlySum (E K early : Nat)
    (stock : K ≤ E) (cost : 128*early ≤ 25*(E+K)) :
    64*early ≤ 25*E := by omega

theorem regular (E hot cool early B R : Nat)
    (partition : E = hot + cool + early)
    (write : hot ≤ B) (read : 5*cool ≤ 2*R)
    (overlap : 64*early ≤ 25*E) :
    195*E ≤ 320*B + 128*R := by omega

theorem lastBuild (M S E charged : Nat)
    (reset : M ≤ 19*E)
    (cost : charged ≤ M+S) :
    charged ≤ 19*E+S := by omega

theorem resets (B E V J normal discount M anchors terminal : Nat)
    (regularAccepted : normal ≤ E) (other : 19*discount ≤ M)
    (cover : M ≤ B) (total : J = normal + discount)
    (first : anchors ≤ 19*E + B)
    (second : terminal ≤ 19*E + B)
    (both : V = anchors + terminal) :
    V ≤ 38*E+2*B ∧ 19*J ≤ 19*E+B := by omega

theorem distinct (L before packet K P : Nat)
    (stock : before + P ≤ 2*L + K) (new : packet ≤ P)
    (progress : 15*K < 2*L) :
    15*(before+packet) ≤ 32*L := by omega

theorem oneBlock (L first last middle : Nat)
    (left : 15*first ≤ 32*L)
    (right : 15*last ≤ 32*L)
    (time : 72*middle ≤ 32*L) :
    45*(first+last+middle) ≤ 212*L := by omega

theorem nextLayer (L old now K P : Nat)
    (level : L ≤ old ∧ old < 2*L)
    (change : old ≤ now+K ∧ now ≤ old+P)
    (progress : 15*K+32*P < 3*L) :
    4*L < 5*now ∧ 32*now < 67*L := by omega

theorem savedWaiting (L warm old recent : Nat)
    (blocked : 32*warm ≥ 5*L)
    (age : warm ≤ old+recent)
    (small : 32*recent < 3*L) :
    L ≤ 16*old := by omega

theorem jointMass (L lower upper : Nat)
    (first : lower ≤ 2*L) (suffix : 32*upper ≤ 67*L) :
    32*(lower+upper) ≤ 131*L := by omega

theorem oneBoundary (leftEnd rightStart center : Nat)
    (serial : leftEnd ≤ rightStart)
    (leftCross : center < leftEnd)
    (rightCross : rightStart ≤ center) :
    False := by omega

theorem splitSpan (start finish center : Nat)
    (a : start ≤ center) (b : center ≤ finish) :
    center-start + (finish-center) = finish-start := by omega

theorem blockedPayment (L F distinctMass boundary middle : Nat)
    (waiting : L ≤ 16*F)
    (common : 32*distinctMass ≤ 131*L)
    (edge : boundary ≤ 3*distinctMass)
    (service : middle ≤ 40*F) :
    2*(boundary+middle) ≤ 473*F := by omega

theorem otherScales (J K R tail giant hit price : Nat)
    (mass : K ≤ J) (last : tail ≤ 2*J)
    (large : giant ≤ 2*(32*J+15*K+72*R))
    (success : 4*hit ≤ 5*K) (failed : 4*price ≤ 5*J) :
    2*(tail+giant+hit+price) ≤ 197*J+288*R := by omega

theorem contacts (J R scale blocked other : Nat)
    (wait : 2*blocked ≤ 473*J)
    (layers : 2*scale ≤ 197*J+288*R)
    (bill : 45*other ≤ 212*scale) :
    90*(blocked+other) ≤ 63049*J+61056*R := by omega

theorem localAccount (V J R P W Q A : Nat)
    (packets : P ≤ J) (renewals : W ≤ J+16*R+Q)
    (billed : 90*Q ≤ 63049*J+61056*R)
    (physical : 16*A ≤ 16*V+16*R+16*J+26*W+21*P) :
    90*A ≤ 90*V+102809*J+101646*R := by omega

theorem allStages (A B R V J E : Nat)
    (normal : 195*E ≤ 320*B+128*R)
    (resets : V ≤ 38*E+2*B) (accepted : 19*J ≤ 19*E+B)
    (physical : 90*A ≤ 90*V+102809*J+101646*R) :
    17550*A ≤ 35083525*B+33418282*R := by omega

theorem exact (B X R A : Nat)
    (rounding : B ≤ X+R)
    (before : 17550*A ≤ 35083525*B+33418282*64*R) :
    17550*A ≤ 35083525*X+2173853573*R := by omega

theorem observed (B X R A : Nat)
    (rounding : B ≤ X+2*R)
    (before : 17550*A ≤ 35083525*B+33418282*64*R) :
    17550*A ≤ 35083525*X+2208937098*R := by omega

theorem finalCoefficients :
    35083525 = 25*1403341 ∧ 17550 = 25*702 ∧
    17550*64 = 1123200 ∧ 2208937098 = 6*368156183 ∧
    1123200 = 6*187200 ∧
    1403341 < 2000*702 ∧ 2173853573 < 2000*1123200 ∧
    368156183 < 2000*187200 := by decide

#print axioms lifetimeNotReused
#print axioms concurrentDistinct
#print axioms stockStep
#print axioms suffixStep
#print axioms earlyPayment
#print axioms earlySum
#print axioms regular
#print axioms lastBuild
#print axioms resets
#print axioms distinct
#print axioms oneBlock
#print axioms nextLayer
#print axioms savedWaiting
#print axioms jointMass
#print axioms oneBoundary
#print axioms splitSpan
#print axioms blockedPayment
#print axioms otherScales
#print axioms contacts
#print axioms localAccount
#print axioms allStages
#print axioms exact
#print axioms observed
#print axioms finalCoefficients
end BlindQueries
