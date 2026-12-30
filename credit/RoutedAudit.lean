import Std

/-! Integral ledgers for the shared directory and exact keys cached on
the first failed candidate check. Prices are expressed in common ticks. -/
namespace RoutedAudit

/-- eps = a/b. The initial capacity is zero. An expansion may jump over
one or more powers of two. No unchanged steps are recorded in this trace. -/
inductive Expansion (a b : Nat) : Nat → Nat → Nat → Prop
  | empty : Expansion a b 0 0 0
  | jump {cap buckets reads next added rekey : Nat}
      (old : Expansion a b cap buckets reads)
      (growth : 2*cap ≤ next)
      (budget : added*a ≤ 2*(next*b))
      (rescan : rekey ≤ cap) :
      Expansion a b next (buckets+added) (reads+rekey)

theorem expansion_bound {a b cap buckets reads : Nat}
    (run : Expansion a b cap buckets reads) :
    buckets*a ≤ 4*(cap*b) ∧ reads ≤ cap := by
  induction run with
  | empty => simp
  | @jump cap buckets reads next added rekey _ growth budget rescan ih =>
    have h := Nat.mul_le_mul_right b growth
    rw [Nat.mul_assoc] at h
    rw [Nat.add_mul]
    omega

theorem global_bound {a b cap buckets reads keys : Nat}
    (run : Expansion a b cap buckets reads)
    (rounded : cap ≤ 2*keys) :
    buckets*a ≤ 8*(keys*b) ∧ reads ≤ 2*keys := by
  have h := expansion_bound run
  have r := Nat.mul_le_mul_right b rounded
  rw [Nat.mul_assoc] at r
  omega

/-- First lookup among all queries and merges with this same row copy
that causes a false probe moves it out of the cold population. It cannot
become cold again until a genuinely new row copy has been written. -/
inductive Headers : Nat → Nat → Nat → Nat → Nat → Prop
  | empty : Headers 0 0 0 0 0
  | install {n cold cached freed mis extra : Nat}
      (old : Headers n cold cached freed mis) :
      Headers (n+extra) (cold+extra) cached freed mis
  | remember {n cold cached freed mis : Nat}
      (old : Headers n (cold+1) cached freed mis) :
      Headers n cold (cached+1) freed (mis+1)
  | removeCold {n cold cached freed mis : Nat}
      (old : Headers n (cold+1) cached freed mis) :
      Headers n cold cached freed mis
  | removeCached {n cold cached freed mis : Nat}
      (old : Headers n cold (cached+1) freed mis) :
      Headers n cold cached (freed+1) mis

theorem remembered_once {n cold cached freed mis : Nat}
    (run : Headers n cold cached freed mis) :
    cold+mis ≤ n ∧ cached+freed = mis := by
  induction run <;> omega

theorem deterministic_probes {n cold cached freed mis real batch rekey keys : Nat}
    (run : Headers n cold cached freed mis)
    (actual : real ≤ batch) (refresh : rekey ≤ 2*keys) (distinct : keys ≤ batch) :
    real+mis+rekey ≤ 3*batch+n := by
  have h := remembered_once run
  omega

theorem per_price {n batch probes opt rho : Nat}
    (physical : probes ≤ 3*batch+n)
    (births : batch*rho ≤ opt) (writes : n*rho ≤ 4*opt) :
    probes*rho ≤ 7*opt := by
  have h := Nat.mul_le_mul_right rho physical
  rw [Nat.add_mul,Nat.mul_assoc] at h
  omega

#print axioms RoutedAudit.expansion_bound
#print axioms RoutedAudit.global_bound
#print axioms RoutedAudit.remembered_once
#print axioms RoutedAudit.deterministic_probes
#print axioms RoutedAudit.per_price
end RoutedAudit

