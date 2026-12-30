import Std

/-! The arithmetic of ordinary/inherited alternation.
Every amount below is the numerator on one arbitrary positive common
denominator, as in PairedAudit.common_denominator and PairedAudit.lift_ratio.
The actual rational thresholds are 122/172 and 147/172. -/
namespace AlternatingAudit

structure Group where
  w : Nat
  v : Nat
  loss : Nat

def Group.duration (g : Group) := g.w+g.v

def total (n f e t : Group) := n.w+f.w+e.w+t.w
def lost (n f e t : Group) := n.loss+f.loss+e.loss+t.loss

/-- Every input activation has old=0. Every other activation has
    actual <= old, since releases and fresh input are separate. -/
inductive Funding : Nat → Nat → Nat → Nat → Prop
  | empty : Funding 0 0 0 0
  | fresh {init issued used loss : Nat} (past : Funding init issued used loss)
      (w : Nat) : Funding (init+w) (issued+w) used loss
  | old {init issued used loss : Nat} (past : Funding init issued used loss)
      (w m : Nat) (drop : w ≤ m) : Funding init (issued+w) (used+m) (loss+(m-w))

theorem loss_identity {birth H M L : Nat} (trace : Funding birth H M L) :
    H+L = birth+M := by
  induction trace <;> omega

theorem compatible {n e t : Group}
    (small : 147*n.v ≤ 172*(n.w+n.loss))
    (supply : 122*n.duration ≤ 172*(e.w+t.w+e.loss+t.loss)) :
    172*n.duration ≤ 147*(n.w+e.w+t.w) + 172*(n.loss+e.loss+t.loss) := by
  have a : 147*n.duration ≤ 319*n.w + 172*n.loss := by
    unfold Group.duration
    omega
  have b := Nat.mul_le_mul_left 172 a
  have c := Nat.mul_le_mul_left 319 supply
  have weighted : 64202*n.duration ≤
      54868*(n.w+e.w+t.w+e.loss+t.loss) + 29584*n.loss := by omega
  have d := Nat.mul_le_mul_left 147 weighted
  omega

/-- n,f have ordinary owners, e,t inherited owners. Only n,e
    contribute an outgoing designated edge. -/
structure Routes (n f e t : Group) : Prop where
  ordinary : n.v+f.v ≤ e.duration
  inherited : e.v+t.v ≤ n.duration
  n_due : 147*n.v ≤ 172*(n.w+n.loss)
  f_due : 147*f.v ≤ 172*(f.w+f.loss)
  copied : 122*n.duration ≤ 172*(e.w+t.w+e.loss+t.loss)

theorem routes_bound {n f e t : Group} (h : Routes n f e t) :
    172*(n.v+f.v+n.w) + 122*f.duration + 147*t.duration ≤
    294*total n f e t + 172*lost n f e t := by
  have a := compatible h.n_due h.copied
  have b := h.ordinary
  have c := h.inherited
  have d := h.f_due
  unfold total lost
  unfold Group.duration at *
  omega

/-- Every imported quantity is a trace-level physical fact or a
    lower-certificate constraint. No competitiveness bound is assumed. -/
structure Account (n f e t : Group) where
  paths : Routes n f e t
  initial : Nat
  used : Nat
  physicalWrites : Nat
  physicalReads : Nat
  archive : Nat
  passiveSaving : Nat
  priorBases : Nat
  priorPrefixes : Nat
  service : Nat
  excess : Nat
  build : Nat
  query : Nat
  issued : Funding initial (total n f e t) used (lost n f e t)
  unspent : used ≤ total n f e t
  writes : physicalWrites ≤ total n f e t + n.w + priorBases + priorPrefixes
  slots : physicalReads + passiveSaving ≤ total n f e t + n.v + f.v + archive
  serviceBound : priorBases ≤ service + passiveSaving
  repeatBound : 172*priorPrefixes ≤ 122*f.duration + 147*t.duration
  inventory : initial + service = total n f e t + excess
  dual : initial + service + archive ≤ build + query

theorem upper {n f e t : Group} (a : Account n f e t) :
    86*(a.physicalWrites+a.physicalReads) ≤ 405*(a.build+a.query) := by
  have losses := loss_identity a.issued
  have unspent := a.unspent
  have paid := a.inventory
  have old : a.service + lost n f e t ≤ total n f e t + a.excess := by omega
  have cap := routes_bound a.paths
  have base := a.serviceBound
  have extra := a.repeatBound
  have r := a.slots
  have w := a.writes
  have internal :
      172*(a.physicalWrites+a.physicalReads) ≤
      810*total n f e t + 172*(a.excess+a.archive) := by omega
  have dual := a.dual
  omega

#print axioms loss_identity
#print axioms compatible
#print axioms routes_bound
#print axioms upper
end AlternatingAudit
