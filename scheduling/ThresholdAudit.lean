import Std

/-! Local proof obligations for threshold.md and threshold_dynamic.md.
All quantities are exact integer ticks after common-denominator scaling.
The assignment-to-column argument is a hypothesis of the final bounds. -/
namespace ThresholdAudit

structure Piece where
  due : Nat
  remaining : Nat → Nat

def Regular (f : Piece) (s : Nat) :=
  ∀ t, s ≤ t → f.remaining t ≤ f.due-t

def Active (s : Nat) (xs : List Piece) := ∀ x ∈ xs, Regular x s
def bank (s : Nat) (xs : List Piece) := (xs.map fun x => x.due-s).sum
def leftAt (t : Nat) (xs : List Piece) := (xs.map fun x => x.remaining t).sum

theorem aggregate {s t : Nat} {xs : List Piece} (reg : Active s xs) (st : s ≤ t) :
    leftAt t xs ≤ bank s xs := by
  induction xs with
  | nil => simp [bank,leftAt]
  | cons p xs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp reg
    have a := head t st
    have b := ih tail
    simp only [bank,leftAt,List.map_cons,List.sum_cons] at b ⊢
    omega

theorem expired {s f t : Nat} {xs : List Piece} (reg : Active s xs)
    (due : ∀ p ∈ xs, p.due ≤ f) (st : s ≤ t) (ft : f ≤ t) :
    leftAt t xs = 0 := by
  induction xs with
  | nil => simp [leftAt]
  | cons p xs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp reg
    obtain ⟨d,r⟩ := List.forall_mem_cons.mp due
    have a := head t st
    have b := ih tail r
    simp only [leftAt,List.map_cons,List.sum_cons] at b ⊢
    omega

theorem crossing {s f e : Nat} {xs : List Piece} (reg : Active s xs)
    (due : ∀ x ∈ xs, x.due ≤ f) (prior : bank s xs ≤ e-f)
    (last : Piece) (deadline : last.due=f) (rl : Regular last s)
    (se : s ≤ f) (fe : f ≤ e) :
    bank s (last::xs) ≤ e-s ∧
    ∀ t, s ≤ t → leftAt t (last::xs) ≤ e-t := by
  constructor
  · simp only [bank,List.map_cons,List.sum_cons] at prior ⊢
    omega
  intro t st
  have h := rl t st
  by_cases stop : f ≤ t
  · have h1 := expired (xs := last::xs)
      (List.forall_mem_cons.mpr ⟨rl,reg⟩)
      (List.forall_mem_cons.mpr ⟨Nat.le_of_eq deadline,due⟩) st stop
    omega
  · have old := aggregate reg st
    simp only [leftAt,List.map_cons,List.sum_cons] at old ⊢
    omega

theorem beforeNext {s f e : Nat} {xs : List Piece} (reg : Active s xs)
    (due : ∀ x ∈ xs, x.due ≤ f) (prior : bank s xs ≤ e-f)
    (t : Nat) (st : s ≤ t) : leftAt t xs ≤ e-t := by
  by_cases ft : f ≤ t
  · rw [expired reg due st ft]
    omega
  · have old := aggregate reg st
    omega

theorem appendBlock {s e c : Nat} {u : Nat → Nat}
    (old : ∀ t, s ≤ t → u t ≤ e-t) :
    Regular ⟨e+c,fun t => u t + (e+c-max t e)⟩ s := by
  intro t st
  have a := old t st
  change u t + (e+c-max t e) ≤ e+c-t
  omega

theorem dropSlots {s : Nat} {f g : Piece}
    (reg : Regular f s) (cap : g.due=f.due)
    (less : ∀ t, g.remaining t ≤ f.remaining t) : Regular g s := by
  intro t st
  rw [cap]
  exact Nat.le_trans (less t) (reg t st)

theorem noShorter {s h e : Nat} (xs ys : List Piece)
    (prior : bank s xs < e-h) (short : ∃ zs, xs=ys++zs) :
    bank s ys < e-h := by
  obtain ⟨zs,rfl⟩ := short
  have hsum (a b : List Nat) : (a++b).sum=a.sum+b.sum := by
    induction a with
    | nil => simp
    | cons x xs ih => simp [ih,Nat.add_assoc]
  simp only [bank,List.map_append,hsum] at prior ⊢
  omega

theorem blockSum (parts : List Nat) (e : Nat) :
    parts.foldl (·+·) e = e+parts.sum := by
  induction parts generalizing e with
  | nil => simp
  | cons a xs ih =>
    simp only [List.foldl_cons,ih,List.sum_cons]
    omega

variable {D A m c U v l K d w B R B₀ H S G Δ cost Φ : Nat}

theorem lock (mass : c+U=m) (unpaid : U ≤ A)
    (credits : K+m=D+A+3*c) : D+2*c ≤ K := by omega

theorem settle (mass : c+U=m) (crossed : v ≤ A)
    (time : D=v+l) (credits : K+m=D+A+3*c) :
    2*(v+m)+l ≤ K+3*U := by omega

theorem reclaimed (clock : l ≤ D) (security : D+2*c ≤ K) :
    l ≤ K ∧ D+c-l ≤ K-l := by omega

theorem fixed (physical : cost+Φ ≤ 3*H+G)
    (trace : H ≤ B₀+S) (against : B₀+S+G ≤ B+R) :
    cost+Φ+2*G ≤ 3*(B+R) := by omega

/-! λ=n/k ≥ 1. Credit K uses the same money unit as n*m, and t ticks
    of physical reads use k*t units. -/
variable {n k : Nat}

theorem scaledLock (rate : k ≤ n)
    (mass : c+U=m) (unpaid : U ≤ A) (cap : A ≤ D)
    (credits : K+n*m=n*D+k*A+(k+2*n)*c) :
    k*D+(k+n)*c ≤ K := by
  have hp := Nat.mul_le_mul_left k unpaid
  have delta := Nat.mul_le_mul_right (D-U) rate
  have hk : k*(D-U)=k*D-k*U := Nat.mul_sub _ _ _
  have hn : n*(D-U)=n*D-n*U := Nat.mul_sub _ _ _
  have a := Nat.mul_le_mul_left k (Nat.le_trans unpaid cap)
  have b := Nat.mul_le_mul_left n (Nat.le_trans unpaid cap)
  rw [← mass] at credits
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at credits ⊢
  omega

theorem scaledSettle (rate : k ≤ n) (crossed : v ≤ A)
    (mass : c+U=m) (loss : w+d=U) (time : D=v+l)
    (credits : K+n*m=n*D+k*A+(k+2*n)*c) :
    (k+n)*(v+c+w)+k*l ≤ K+(k+2*n)*w+n*d := by
  have a := Nat.mul_le_mul_left k crossed
  have b := Nat.mul_le_mul_right l rate
  rw [← mass,← loss,time] at credits
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at credits ⊢
  omega

theorem scaledZero (fund : (k+n)*v ≤ K) : n*v+k*v ≤ K := by
  rw [Nat.add_mul] at fund
  omega

theorem scaledFactor
    (fund : 571*cost+Φ ≤ 2131*H+780*Δ+571*G)
    (service : H ≤ B₀+S) (drop : Δ ≤ B₀)
    (birth : 780*B₀ ≤ 571*B)
    (against : 780*(B₀+S+G) ≤ 571*B+780*R) :
    780*cost ≤ 2911*(B+R) := by omega

#print axioms aggregate
#print axioms expired
#print axioms crossing
#print axioms beforeNext
#print axioms appendBlock
#print axioms dropSlots
#print axioms noShorter
#print axioms blockSum
#print axioms lock
#print axioms settle
#print axioms reclaimed
#print axioms fixed
#print axioms scaledLock
#print axioms scaledSettle
#print axioms scaledZero
#print axioms scaledFactor

end ThresholdAudit
