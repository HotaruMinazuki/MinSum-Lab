import Std

/-! Exact common-denominator accounting for served_dynamic.md.
This file verifies local balances, the per-unit trace inequalities,
and the telescoping argument. The construction of the trace from
the scheduler and the comparator interval argument are separate. -/
namespace ServedAudit

structure Amount where
  num : Nat
  den : Nat
  positive : 0 < den

def Exact (q : Nat) (a : Amount) (x : Nat) := x * a.den = a.num * q

theorem common (xs : List Amount) :
    ∃ q, 0 < q ∧ ∀ a ∈ xs, ∃ x, Exact q a x := by
  induction xs with
  | nil => exact ⟨1, by decide, by simp⟩
  | cons a xs ih =>
    obtain ⟨q,pos,rest⟩ := ih
    refine ⟨a.den*q,Nat.mul_pos a.positive pos,?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | tail
    · exact ⟨b.num*q, by unfold Exact; ac_rfl⟩
    · obtain ⟨x,hx⟩ := rest b tail
      refine ⟨x*a.den,?_⟩
      unfold Exact at *
      calc
        _ = x*b.den*a.den := by ac_rfl
        _ = b.num*q*a.den := by rw [hx]
        _ = _ := by ac_rfl

theorem rationalFour {alg cmp : Amount} {q x y : Nat}
    (positive : 0 < q) (ha : Exact q alg x) (hb : Exact q cmp y)
    (ticks : x ≤ 4*y) : alg.num*cmp.den ≤ 4*cmp.num*alg.den := by
  apply Nat.le_of_mul_le_mul_right _ positive
  unfold Exact at ha hb
  calc
    _ = (alg.num*q)*cmp.den := by ac_rfl
    _ = x*(alg.den*cmp.den) := by rw [← ha]; ac_rfl
    _ ≤ 4*y*(alg.den*cmp.den) := Nat.mul_le_mul_right _ ticks
    _ = 4*(y*cmp.den)*alg.den := by ac_rfl
    _ = _ := by rw [hb]; ac_rfl

/-! Each unit is born with its first assignment. The last two parameters
    record whether its loss will be claimed and used for an extra receipt.
    The claim can be marked retrospectively on the death transition. -/
inductive UnitPath : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Prop
  | birth : UnitPath 1 0 1 0 0 0 0
  | finish {h s} : UnitPath 1 0 h s 0 0 0 → UnitPath 1 1 h (s+1) 0 0 0
  | renew {h s} : UnitPath 1 1 h s 0 0 0 → UnitPath 1 0 (h+1) s 0 0 0
  | erase {p h s d x} (live : UnitPath 1 p h s 0 0 0)
      (once : d ≤ 1) (paid : x ≤ p) (claimed : x ≤ d) :
      UnitPath 0 0 h s p d x

theorem unitIdentity {a p h s e d x : Nat} (tr : UnitPath a p h s e d x) :
    h+e+p = 1+s ∧ d+a ≤ 1 ∧ x ≤ e := by
  induction tr <;> omega

structure Charge where
  h : Nat
  s : Nat
  e : Nat
  d : Nat
  x : Nat

def Certified (c : Charge) := ∃ a p, UnitPath a p c.h c.s c.e c.d c.x
def total (xs : List Charge) (f : Charge → Nat) := (xs.map f).sum

theorem receiptSum (xs : List Charge) (ok : ∀ c ∈ xs, Certified c) :
    total xs Charge.h+total xs Charge.e ≤ xs.length+total xs Charge.s ∧
    total xs Charge.d ≤ xs.length ∧ total xs Charge.x ≤ total xs Charge.e := by
  induction xs with
  | nil => simp [total]
  | cons c cs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ok
    obtain ⟨a,p,t⟩ := head
    have h := unitIdentity t
    have b := ih tail
    simp only [total,List.map_cons,List.sum_cons,List.length_cons] at b ⊢
    omega

/-! A pointwise certificate for the maximum defining R. No maximum on
    a nonempty set has to be extracted in these envelope inequalities. -/
def Covers (s e r : Nat) (u : Nat → Nat) :=
  ∀ t, s ≤ t → t ≤ e → t + u t ≤ s + r

theorem decline {s f e r : Nat} {u w : Nat → Nat}
    (clock : s ≤ f) (live : f ≤ e) (old : Covers s e r u)
    (loss : ∀ t, w t ≤ u t) :
    f-s ≤ r ∧ Covers f e (r-(f-s)) w := by
  have a := old f clock live
  constructor
  · omega
  intro t ft te
  have b := old t (by omega) te
  have c := loss t
  omega

theorem mergeSame {s e r a : Nat} {u w : Nat → Nat}
    (anchor : Covers s e r u) (other : ∀ t, s ≤ t → w t ≤ a) :
    Covers s e (r+a) (fun t => u t + w t) := by
  intro t st te
  have h := anchor t st te
  have z := other t st
  change t+(u t + w t) ≤ s+(r+a)
  omega

theorem mergeLater {s e a : Nat} {u : Nat → Nat}
    (bound : ∀ t, s ≤ t → u t ≤ a) :
    Covers s e (a+(e-s)) u := by
  intro t st te
  have h := bound t st
  omega

theorem earlyEnvelope {s e c a : Nat} {u : Nat → Nat}
    (before : ∀ t, s ≤ t → t ≤ e → u t ≤ c+a)
    (after : ∀ t, e ≤ t → t ≤ e+c → t+u t ≤ e+c) :
    Covers s (e+c) (e-s+c+a) u := by
  intro t st te
  by_cases h : t ≤ e
  · have b := before t st h
    omega
  · have b := after t (by omega) te
    omega

theorem heldRelease {r r' k t n : Nat}
    (reserved : r ≤ k) (decrease : r'+n*t ≤ r) : r' ≤ k-n*t := by omega

variable {p b v l m d x w c U A K r : Nat}

theorem born (w : Nat) : w+w+w+w ≤ 4*w := by omega

theorem park (pack : p ≤ v) : p+l ≤ v+l := by omega

theorem solo (w d : Nat) : 2*w ≤ 4*w+d := by omega

theorem direct (take : v+p ≤ b) (target : w+d=b)
    (fund : v ≤ K+p) : 2*(v+w) ≤ K+d+4*w := by omega

theorem gapReserve (mass : m=v) : A+l ≤ v+l+A-m := by omega

theorem wholeReserve (mass : m ≤ v+l) : A ≤ v+l+A-m := by omega

theorem whole (threshold : v ≤ m) (old : U ≤ A)
    (target : w+d=m) (receipt : x=d-U) (fund : K+m=v+A) :
    2*(v+w) ≤ K+d+x+4*w := by omega

theorem receipt (missing : d ≤ U+c) : d-U ≤ c := by omega

theorem holdReserve (small : p ≤ v) : A+l ≤ v+l+A-p := by omega

theorem holdTwo (mass : m=p+b) (small : 3*c<m)
    (overflow : v+l<m) (balance : m=U+c) (old : U ≤ A)
    (target : d+w=m) (pair : p ≤ 2*b) (fund : K+p+l=v+A) :
    2*(v+w)+w ≤ K+d+4*w := by omega

theorem holdOneReset (mass : m=p+b) (small : 3*c<m) (head : p<v)
    (overflow : v+l<m) (balance : m=U+c) (old : U ≤ A)
    (target : d+w=p) (single : 2*b<p) (fund : K+p+l=v+A)
    (failed : K+d+4*w < 2*(v+w)) : 0<d ∧ v<K+d := by omega

theorem holdOne (mass : m=p+b) (small : 3*c<m) (head : p<v)
    (overflow : v+l<m) (balance : m=U+c) (old : U ≤ A)
    (target : d+w=p) (single : 2*b<p) (fund : K+p+l=v+A) :
    2*(v+w) ≤ K+d+4*w ∨ (0<d ∧ v<K+d) := by
  by_cases h : 2*(v+w) ≤ K+d+4*w
  · exact Or.inl h
  · exact Or.inr (holdOneReset mass small head overflow balance old target
                   single fund (by omega))

theorem early (threshold : m ≤ 3*c) : v+l+c+A+m ≤ v+l+A+4*c := by omega

theorem late (mass : m=c+U) (threshold : v ≤ m)
    (old : U ≤ A) (target : w+d=U) (fund : K+m=v+A+4*c) :
    2*(v+c+w) ≤ K+4*w+d := by omega

theorem bridge (fund : 2*v ≤ K+d+x) : v+v ≤ K+d+x := by omega

/-! A list of already checked local accounting inequalities composes
    with arbitrary preemption points and any nonnegative terminal bank. -/
structure Event where
  debit : Nat
  credit : Nat

inductive Paid : Nat → List Event → Nat → Prop
  | nil (a) : Paid a [] a
  | cons {a b c : Nat} {x : Event} {xs : List Event}
      (step : x.debit+b ≤ a+x.credit) (tail : Paid b xs c) :
      Paid a (x::xs) c

theorem telescope {a b : Nat} {xs : List Event} (ok : Paid a xs b) :
    (xs.map Event.debit).sum+b ≤ a+(xs.map Event.credit).sum := by
  induction ok with
  | nil => simp
  | cons step tail ih =>
    simp only [List.map_cons,List.sum_cons]
    omega

theorem exactFour {alg W I F V G B R : Nat}
    {grants : List Charge} {events : List Event} {finish : Nat}
    (units : ∀ z ∈ grants, Certified z)
    (paid : Paid 0 events finish)
    (credits : (events.map Event.credit).sum ≤
      4*total grants Charge.h + total grants Charge.d + total grants Charge.x)
    (debits : W+I+F+V+grants.length ≤ (events.map Event.debit).sum)
    (physical : alg ≤ W+I+V+F+G)
    (compare : grants.length+total grants Charge.s+G ≤ B+R) :
    alg+finish+3*total grants Charge.e+3*G ≤ 4*(B+R) := by
  have receipts := receiptSum grants units
  have trace := telescope paid
  omega

/-! Local inequalities needed for the event bound. -/
theorem growth {a z : Nat} (delay : a ≤ v) (overflow : v+l < p+b)
    (head : 2*b<p) (nextDirect : p+b ≤ z) : b < p ∧ a<z := by omega

theorem noTwoDrops {b p z : Nat} (head : 2*b<p) (next : 2*z<b) :
    b+z < p := by omega

#print axioms common
#print axioms rationalFour
#print axioms unitIdentity
#print axioms receiptSum
#print axioms decline
#print axioms mergeSame
#print axioms mergeLater
#print axioms earlyEnvelope
#print axioms heldRelease
#print axioms born
#print axioms park
#print axioms solo
#print axioms direct
#print axioms gapReserve
#print axioms wholeReserve
#print axioms whole
#print axioms receipt
#print axioms holdReserve
#print axioms holdTwo
#print axioms holdOneReset
#print axioms holdOne
#print axioms early
#print axioms late
#print axioms bridge
#print axioms telescope
#print axioms exactFour
#print axioms growth
#print axioms noTwoDrops

end ServedAudit
