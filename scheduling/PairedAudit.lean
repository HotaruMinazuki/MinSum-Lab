import Std

/-!
  A rational-arithmetic certificate for matched inheritance.
  A common denominator is chosen for each finite family, including service
  integrals. No rounding of record weights or fractional times is involved.
  The trace-to-ledger invariants are specified separately from the algebra.
-/
namespace PairedAudit

structure Amount where
  num : Nat
  den : Nat
  positive : 0 < den

def Exact (d : Nat) (x : Amount) (n : Nat) : Prop := n * x.den = x.num * d

theorem common_denominator (xs : List Amount) :
    ∃ d, 0 < d ∧ ∀ x ∈ xs, ∃ n, Exact d x n := by
  induction xs with
  | nil => exact ⟨1, by decide, by simp⟩
  | cons q qs ih =>
    obtain ⟨d, pos, rest⟩ := ih
    refine ⟨q.den*d, Nat.mul_pos q.positive pos, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | tail
    · exact ⟨x.num*d, by unfold Exact; ac_rfl⟩
    · obtain ⟨n, hn⟩ := rest x tail
      refine ⟨n*q.den, ?_⟩
      unfold Exact at *
      calc
        n * q.den * x.den = n * x.den * q.den := by ac_rfl
        _ = x.num * d * q.den := by rw [hn]
        _ = x.num * (q.den*d) := by ac_rfl

def Ratio (numerator denominator : Nat) (alg build read : Amount) : Prop :=
  denominator * alg.num * build.den * read.den ≤
  numerator * (build.num*read.den + read.num*build.den) * alg.den

theorem lift_ratio {a b r : Amount} {d m n q x y : Nat} (positive : 0 < d)
    (ha : Exact d a m) (hb : Exact d b n) (hr : Exact d r q)
    (ticks : y*m ≤ x*(n+q)) : Ratio x y a b r := by
  unfold Exact at *
  have cross := Nat.mul_le_mul_right (a.den*b.den*r.den) ticks
  have left : y*m*(a.den*b.den*r.den) = y*a.num*b.den*r.den*d := by
    calc
      _ = y*(m*a.den)*b.den*r.den := by ac_rfl
      _ = _ := by rw [ha]; ac_rfl
  have right : x*(n+q)*(a.den*b.den*r.den) =
      x*(b.num*r.den + r.num*b.den)*a.den*d := by
    calc
      _ = x*((n*b.den)*r.den+(q*r.den)*b.den)*a.den := by
        simp only [Nat.mul_add, Nat.add_mul]
        congr 1 <;> ac_rfl
      _ = _ := by
        rw [hb,hr]
        simp only [Nat.mul_add, Nat.add_mul]
        congr 1 <;> ac_rfl
  rw [left, right] at cross
  exact Nat.le_of_mul_le_mul_right cross positive

/-! An edge stores the source's nominal weight, the next wait, and the
    nonnegative saving, which is zero if this edge is not selected. -/
structure Edge where
  cost : Nat
  wait : Nat
  gain : Nat

inductive Path (kn kd : Nat) (fixed : Bool) : Option Nat → List Edge → Prop
  | done (prev) : Path kn kd fixed prev []
  | skip {w v : Nat} {xs : List Edge}
      (light : kd*v < kn*w) (tail : Path kn kd fixed none xs) :
      Path kn kd fixed none (⟨w,v,0⟩::xs)
  | take {w v g : Nat} {xs : List Edge}
      (big : kn*w ≤ kd*v) (saved : v = w+g)
      (tail : Path kn kd fixed (some v) xs) :
      Path kn kd fixed none (⟨w,v,g⟩::xs)
  | blocked {u w v : Nat} {xs : List Edge}
      (left : v ≤ w+u) (size : fixed = true → 4*u ≤ 5*w)
      (tail : Path kn kd fixed none xs) :
      Path kn kd fixed (some u) (⟨w,v,0⟩::xs)

def totalW (xs : List Edge) := (xs.map Edge.cost).sum
def totalV (xs : List Edge) := (xs.map Edge.wait).sum
def totalG (xs : List Edge) := (xs.map Edge.gain).sum

/-- The five spare units per selected wait cover the immediately
    following blocked edge, even when the path stops after selection. -/
theorem static_path {xs : List Edge} {prev : Option Nat}
    (trace : Path 14 9 true prev xs) :
    9*totalV xs ≤ 14*(totalW xs+totalG xs) + 5*prev.getD 0 := by
  induction trace with
  | done => simp [totalW,totalV,totalG]
  | skip _ _ ih | take _ _ _ ih =>
    simp only [totalW,totalV,totalG,List.map_cons,List.sum_cons,Option.getD] at *
    omega
  | blocked _ cap _ ih =>
    have h := cap rfl
    simp only [totalW,totalV,totalG,List.map_cons,List.sum_cons,Option.getD] at *
    omega

/-- No comparison between the incoming wait and the new actual weight
    is permitted in the non-increasing model. -/
theorem decay_path {xs : List Edge} {prev : Option Nat}
    (trace : Path 3 2 false prev xs) :
    2*totalV xs ≤ 3*totalW xs + 6*totalG xs + 2*prev.getD 0 := by
  induction trace with
  | done => simp [totalW,totalV,totalG]
  | skip _ _ ih | take _ _ _ ih | blocked _ _ _ ih =>
    simp only [totalW,totalV,totalG,List.map_cons,List.sum_cons,Option.getD] at *
    omega

theorem sum_append_nat (a b : List Nat) : (a++b).sum = a.sum+b.sum := by
  induction a with
  | nil => simp
  | cons w ws ih => simp [ih,Nat.add_assoc]

theorem static_forest {ps : List (List Edge)} (ok : ∀ p ∈ ps, Path 14 9 true none p) :
    9*totalV ps.flatten ≤ 14*(totalW ps.flatten+totalG ps.flatten) := by
  induction ps with
  | nil => simp [totalW,totalV,totalG]
  | cons p ps ih =>
    obtain ⟨first,tail⟩ := List.forall_mem_cons.mp ok
    have a := static_path first
    have b := ih tail
    simp only [List.flatten_cons,totalW,totalV,totalG,Option.getD,
      List.map_append,sum_append_nat] at a b ⊢
    omega

theorem decay_forest {ps : List (List Edge)} (ok : ∀ p ∈ ps, Path 3 2 false none p) :
    2*totalV ps.flatten ≤ 3*totalW ps.flatten + 6*totalG ps.flatten := by
  induction ps with
  | nil => simp [totalW,totalV,totalG]
  | cons p ps ih =>
    obtain ⟨first,tail⟩ := List.forall_mem_cons.mp ok
    have a := decay_path first
    have b := ih tail
    simp only [List.flatten_cons,totalW,totalV,totalG,Option.getD,
      List.map_append,sum_append_nat] at a b ⊢
    omega

/-! In an early passive packing, earlier service on an atom already
    pays the elapsed fraction of its current weight. What is unpaid
    fits into its unused service time. -/
theorem service_remainder {current elapsed nominal paid : Nat}
    (live : current ≤ nominal) (span : elapsed ≤ nominal)
    (earned : elapsed*current ≤ paid*nominal) :
    current ≤ paid+(nominal-elapsed) := by
  by_cases empty : nominal = 0
  · omega
  have tail := Nat.mul_le_mul_left (nominal-elapsed) live
  have h := Nat.add_le_add earned tail
  rw [← Nat.add_mul, Nat.add_sub_of_le span, ← Nat.add_mul, Nat.mul_comm nominal] at h
  exact Nat.le_of_mul_le_mul_right h (by omega)

def remaining (start duration now : Nat) := duration - (now-start)

theorem adjacent_tail {start a b now : Nat} (live : now ≤ start+a+b) :
    remaining start a now + remaining (start+a) b now ≤ start+a+b-now := by
  unfold remaining
  omega

theorem packed_base {start a b now x y p q : Nat} (live : now ≤ start+a+b)
    (old : x ≤ p + remaining start a now)
    (owner : y ≤ q + remaining (start+a) b now) :
    x+y ≤ p+q+(start+a+b-now) := by
  have h := adjacent_tail live
  omega

/-! Separation of proof obligations. These assumptions record physical
    writes, immutable-file retirement, disjoint service resources, and the
    two classes of arbitrary comparison columns. They are not assumptions
    on the offline solution's merge order. -/
structure Ledger where
  H : Nat
  V : Nat
  U : Nat
  Vs : Nat
  G : Nat
  J : Nat
  S : Nat
  E : Nat
  P : Nat
  Z : Nat
  initial : Nat
  writes : Nat
  reads : Nat
  copies : Nat
  recovered : Nat
  build : Nat
  query : Nat
  oldClass : Nat
  lateClass : Nat
  paths : List (List Edge)
  waitSum : V = totalV paths.flatten
  sourceSum : U = totalW paths.flatten
  savingSum : G = totalG paths.flatten
  paid : writes ≤ H + copies + P
  retired : reads + recovered + J ≤ H + V + Z
  net : recovered = G + copies
  carry : initial + S = H + E
  covered : S + Z ≤ oldClass + lateClass
  oldBound : initial + oldClass ≤ build
  lateBound : lateClass ≤ query

def Ledger.cost (l : Ledger) := l.writes + l.reads

theorem physical (l : Ledger) : l.cost+l.G+l.J ≤ 2*l.H+l.V+l.P+l.Z := by
  have a := l.paid
  have b := l.retired
  have c := l.net
  unfold Ledger.cost
  omega

theorem dual (l : Ledger) : l.H+l.E+l.Z ≤ l.build+l.query := by
  have a := l.covered
  have b := l.oldBound
  have c := l.lateBound
  have d := l.carry
  omega

structure Static (l : Ledger) : Prop where
  path : ∀ p ∈ l.paths, Path 14 9 true none p
  length : 4*l.V ≤ 5*l.H
  source : 4*(l.U+l.Vs) ≤ 5*l.H
  other : 4*l.V+5*l.U ≤ 5*l.H+4*l.Vs
  pack : 5*l.P ≤ 4*(l.H+l.V)

theorem static_source {l : Ledger} (ok : Static l) :
    9*l.U+4*l.V ≤ 10*l.H := by
  have a := ok.source
  have b := ok.other
  omega

theorem static_mix {H V U G A Z : Nat}
    (cost : 5*A+5*G ≤ 14*H+9*V+5*Z)
    (pair : 9*V ≤ 14*(U+G))
    (src : 9*U+4*V ≤ 10*H)
    (wait : 4*V ≤ 5*H) :
    2520*A ≤ 12101*H+2520*Z := by
  have a := Nat.mul_le_mul_left 504 cost
  have b := Nat.mul_le_mul_left 180 pair
  have c := Nat.mul_le_mul_left 280 src
  have d := Nat.mul_le_mul_left 449 wait
  omega

theorem static_ticks {l : Ledger} (ok : Static l) :
    2520*l.cost ≤ 12101*(l.build+l.query) := by
  have money := physical l
  have pack := ok.pack
  have bound : 5*l.cost+5*l.G ≤ 14*l.H+9*l.V+5*l.Z := by omega
  have pair := static_forest ok.path
  rw [← l.waitSum,← l.sourceSum,← l.savingSum] at pair
  have cost := static_mix bound pair (static_source ok) ok.length
  have original := dual l
  omega

structure Decay (l : Ledger) where
  path : ∀ p ∈ l.paths, Path 3 2 false none p
  length : 7*l.V ≤ 8*l.H
  pack : 8*l.P ≤ 7*(l.H+l.V)
  base : Nat
  repeats : Nat
  passive : l.P = base+repeats
  basePaid : base ≤ l.S+l.J
  repeatBound : 8*repeats+7*(l.U+l.Vs) ≤ 7*(l.H+l.V)
  issuedSource : Nat
  issuedOther : Nat
  usedSource : Nat
  usedOther : Nat
  oldIssued : l.H = l.initial + issuedSource + issuedOther
  notRising : issuedSource ≤ usedSource
  otherIssued : issuedOther+l.U ≤ l.H
  otherTime : 7*l.V ≤ 8*usedOther + 7*l.Vs
  used : usedSource+usedOther ≤ l.H

theorem decay_paid {l : Ledger} (ok : Decay l) :
    8*(l.S+l.U)+7*l.V ≤ 16*l.H+7*l.Vs+8*l.E := by
  have a := ok.oldIssued
  have b := ok.notRising
  have c := ok.otherIssued
  have d := ok.otherTime
  have e := ok.used
  have f := l.carry
  omega

theorem decay_secondary {l : Ledger} (ok : Decay l) :
    8*l.cost+8*l.G+15*l.U ≤ 39*l.H+8*l.V+8*l.E+8*l.Z := by
  have p := physical l
  have a := ok.passive
  have b := ok.basePaid
  have c := ok.repeatBound
  have d := decay_paid ok
  omega

/-- Combine the two independent ledgers in proportions 11 to 4.
    This cancels both the source mass and the matched-edge gain. -/
theorem decay_mix {H V U G A Z E : Nat}
    (main : 8*A+8*G ≤ 23*H+15*V+8*Z)
    (alternative : 8*A+8*G+15*U ≤ 39*H+8*V+8*E+8*Z)
    (pair : 2*V ≤ 3*U+6*G)
    (wait : 7*V ≤ 8*H) :
    840*A ≤ 4119*H+224*E+840*Z := by
  have a := Nat.mul_le_mul_left 11 main
  have b := Nat.mul_le_mul_left 4 alternative
  have c := Nat.mul_le_mul_left 20 pair
  have d : 120*A ≤ 409*H+157*V+32*E+120*Z := by omega
  have x := Nat.mul_le_mul_left 7 d
  have y := Nat.mul_le_mul_left 157 wait
  omega

theorem decay_ticks {l : Ledger} (ok : Decay l) :
    280*l.cost ≤ 1373*(l.build+l.query) := by
  have money := physical l
  have pack := ok.pack
  have bound : 8*l.cost+8*l.G ≤ 23*l.H+15*l.V+8*l.Z := by omega
  have pair := decay_forest ok.path
  rw [← l.waitSum,← l.sourceSum,← l.savingSum] at pair
  have cost := decay_mix bound (decay_secondary ok) pair ok.length
  have original := dual l
  omega

structure Values (l : Ledger) (A B R : Amount) where
  d : Nat
  positive : 0 < d
  alg : Exact d A l.cost
  build : Exact d B l.build
  query : Exact d R l.query

theorem static_rational {l : Ledger} {A B R : Amount}
    (v : Values l A B R) (ok : Static l) : Ratio 12101 2520 A B R :=
  lift_ratio v.positive v.alg v.build v.query (static_ticks ok)

theorem decay_rational {l : Ledger} {A B R : Amount}
    (v : Values l A B R) (ok : Decay l) : Ratio 1373 280 A B R :=
  lift_ratio v.positive v.alg v.build v.query (decay_ticks ok)

#print axioms common_denominator
#print axioms lift_ratio
#print axioms static_path
#print axioms decay_path
#print axioms static_forest
#print axioms decay_forest
#print axioms service_remainder
#print axioms adjacent_tail
#print axioms packed_base
#print axioms static_source
#print axioms static_mix
#print axioms decay_paid
#print axioms decay_secondary
#print axioms decay_mix
#print axioms static_rational
#print axioms decay_rational

end PairedAudit
