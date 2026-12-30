import Std

/-! The reusable file invariant and accounting equations for cascade.md.
    beta = 1125/1000, g = 1422/1000, k = 71/20.  All numbers are
    nonnegative integer ticks after choosing a common denominator. -/
namespace CascadeAudit

variable {D p b z L x M Q δ u v K H V N S B R T B₀ : Nat}

def Valid (D L p : Nat) : Prop :=
  20*L ≤ 3*D ∧ 71*L ≤ 20*p ∧ 8*(L+p) ≤ 9*D

def Miss (D L p b x : Nat) : Prop :=
  9*D < 8*(L+p+b) ∧
  1422*p+1125*x < 1000*(D+L) ∧
  1422*(p+b)+1125*x < 1000*(D+L+p)

def Hold (D L p b x z : Nat) : Prop :=
  0<L ∧ x ≤ z ∧ 1000*(D+L+p+x) ≤ 1000*z+1125*x+1422*(p+b)

def Trigger (D L Q u v M K : Nat) : Prop :=
  u+v = D ∧ 1000*(L+Q+v) ≤ 1125*u + 1422*M + 1000*K

theorem no_overrun (valid : Valid D L p) :
    1000*(D+L) ≤ 1422*p+1125*D := by
  unfold Valid at valid
  omega

/-- Testing the ordinary and held-front payments before passing the
debit supplies a lower bound on the weight of the selected prefix. -/
theorem prefix_floor (miss : Miss D L p b x)
    (marked : 71*L ≤ 20*z) (nohold : ¬ Hold D L p b x z) :
    2399*D+4512*L+500*x < 4000*p := by
  unfold Miss at miss
  unfold Hold at nohold
  omega

theorem pass_mark {D' w : Nat}
    (miss : Miss D L p b x)
    (marked : 71*L ≤ 20*z) (nohold : ¬ Hold D L p b x z)
    (carry : 1000*K+1422*p+1125*x = 1000*(D+L))
    (delay : x+v=D) (child : D'=v+w) :
    0<K ∧ 20*K ≤ 3*D' ∧ 71*K ≤ 20*b := by
  have low := prefix_floor miss marked nohold
  unfold Miss at miss
  omega

theorem terminal (valid : Valid D L p)
    (extension : δ=0 ∨ 1125*δ + 1422*p ≤ 1000*(D+L))
    (spend : Q ≤ p+δ) : 1000*(L+Q) ≤ 1125*D := by
  unfold Valid at valid
  omega

theorem terminal_marked (valid : Valid D L p)
    (miss : Miss D L p b x) (hold : Hold D L p b x z)
    (budget : Q+z ≤ p+2*x) : 1000*(L+Q) ≤ 1125*D := by
  unfold Hold at hold
  unfold Miss at miss
  apply terminal (δ := x) valid <;> omega

theorem trigger_empty (debt : 20*L ≤ 3*D)
    (large : 9*D < 8*(L+b)) (wait : u+v = D) :
    Trigger D L 0 u v b 0 := by
  unfold Trigger
  omega

theorem trigger_normal (wait : u+v = D)
    (alarm : 1000*(D+L) ≤ 1125*u+1422*p) :
    Trigger D L u u v p 0 := by
  unfold Trigger
  omega

theorem trigger_pair (wait : x+v = D)
    (joint : 1000*(D+L+p) ≤ 1125*x + 1422*(p+b)) :
    Trigger D L (x+p) x v (p+b) 0 := by
  unfold Trigger
  omega

theorem trigger_pass (wait : x+v = D)
    (carry : 1000*K + 1422*p + 1125*x = 1000*(D+L)) :
    Trigger D L x x v p K := by
  unfold Trigger
  omega

theorem trigger_marked (wait : x+v = D)
    (hold : Hold D L p b x z) (budget : Q+z ≤ p+2*x) :
    Trigger D L Q x v (p+b) 0 := by
  unfold Hold at hold
  unfold Trigger
  omega

structure Entry where
  life : Nat
  debit : Nat
  charge : Nat
  cut : Nat
  wait : Nat
  nominal : Nat
  credit : Nat

def Correct (r : Entry) : Prop :=
  Trigger r.life r.debit r.charge r.cut r.wait r.nominal r.credit

theorem terminal_entry (cap : 1000*(L+Q) ≤ 1125*D) :
    Correct ⟨D,L,Q,D,0,0,0⟩ := by
  simp [Correct,Trigger,cap]

def total (xs : List Entry) (f : Entry → Nat) := (xs.map f).sum

theorem sum_entries (xs : List Entry) (all : ∀ r ∈ xs, Correct r) :
    total xs Entry.cut + total xs Entry.wait = total xs Entry.life ∧
    1000*(total xs Entry.debit+total xs Entry.charge+total xs Entry.wait) ≤
    1125*total xs Entry.cut + 1422*total xs Entry.nominal + 1000*total xs Entry.credit := by
  induction xs with
  | nil => simp [total]
  | cons r rs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp all
    have step := ih tail
    unfold Correct Trigger at head
    simp only [total,List.map_cons,List.sum_cons] at step ⊢
    omega

theorem cancel (xs : List Entry) (all : ∀ r ∈ xs, Correct r)
    (debits : total xs Entry.debit = total xs Entry.credit)
    (lifetimes : total xs Entry.life = H+V)
    (waits : total xs Entry.wait = V)
    (charges : total xs Entry.charge = Q)
    (nominals : total xs Entry.nominal = N) :
    1000*(Q+V) ≤ 1125*H + 1422*N := by
  have sum := sum_entries xs all
  omega

theorem cost (nominal : N ≤ H) (service : H ≤ B₀+S)
    (physical : T ≤ B₀+S+H+V+Q)
    (ledger : 1000*(Q+V) ≤ 1125*H+1422*N) :
    1000*T ≤ 4547*(B₀+S) := by omega

theorem smoothed (budget : 1000*T ≤ 4547*(B₀+S))
    (comparison : 32768*(B₀+S) ≤ 32768*B+32769*R) :
    32768000*T ≤ 149000643*(B+R) ∧ 1000*T ≤ 4548*(B+R) := by omega

#print axioms prefix_floor
#print axioms pass_mark
#print axioms terminal_marked
#print axioms trigger_marked
#print axioms cancel
#print axioms cost
#print axioms smoothed

end CascadeAudit
