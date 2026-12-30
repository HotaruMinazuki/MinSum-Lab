import Std

/-! Finite rational traces scaled by a common denominator.
    beta = 231/209, g = 304/209, c = 267/3344, a = 10507/3344.
    We verify the local inequalities and the global cancellation algebra.
    The geometric service argument and file-generation mapping are separate. -/
namespace EscrowAudit

variable {D p b z L x M Q δ u v K H V N S B R T B₀ : Nat}

def Mark (D L z : Nat) : Prop :=
  25*L ≤ 3*D ∧ 267*D + 10507*L ≤ 3344*z

def Miss (D L p b x : Nat) : Prop :=
  21*D < 19*(L+p+b) ∧
  304*p + 231*x < 209*(D+L) ∧
  304*(p+b) + 231*x < 209*(D+L+p)

def Valid (D L p : Nat) : Prop :=
  25*L ≤ 3*D ∧ 3*L ≤ p ∧ 19*(L+p) ≤ 21*D

def Trigger (D L Q u v M K : Nat) : Prop :=
  u+v = D ∧ 209*(L+Q+v) ≤ 231*u + 304*M + 209*K

theorem mark_fits (h : Mark D L z) (first : z ≤ p)
    (prefixCap : 19*(L+p) ≤ 21*D) : Valid D L p := by
  unfold Mark at h
  unfold Valid
  omega

theorem no_overrun (valid : Valid D L p) :
    209*(D+L) ≤ 304*p+231*D := by
  unfold Valid at valid
  omega

theorem pass_mark {D' w : Nat}
    (miss : Miss D 0 p b x)
    (carry : 209*K+304*p+231*x = 209*D)
    (delay : x+v=D) (fall : w ≤ p) (child : D'=v+w) :
    0<K ∧ Mark D' K b := by
  unfold Miss at miss
  unfold Mark
  omega

theorem marked_gap (miss : Miss D L p b x) (mark : Mark D L z) :
    x < z ∧ 209*(D+L+x+p) ≤ 231*x + 304*(p+b) + 209*z := by
  unfold Miss at miss
  unfold Mark at mark
  omega

theorem terminal (valid : Valid D L p)
    (extension : δ=0 ∨ 231*δ + 304*p ≤ 209*(D+L))
    (spend : Q ≤ p+δ) : 209*(L+Q) ≤ 231*D := by
  unfold Valid at valid
  omega

theorem terminal_marked (valid : Valid D L p) (miss : Miss D L p b x)
    (mark : Mark D L z) (budget : Q+z ≤ p+2*x) :
    209*(L+Q) ≤ 231*D := by
  have gap := marked_gap miss mark
  unfold Miss at miss
  apply terminal (δ := x) valid <;> omega

theorem trigger_empty (debt : 25*L ≤ 3*D)
    (large : 21*D < 19*(L+b)) (wait : u+v = D) :
    Trigger D L 0 u v b 0 := by
  unfold Trigger
  omega

theorem trigger_normal (wait : u+v = D)
    (alarm : 209*(D+L) ≤ 231*u+304*p) :
    Trigger D L u u v p 0 := by
  unfold Trigger
  omega

theorem trigger_pair (wait : x+v = D)
    (joint : 209*(D+L+p) ≤ 231*x + 304*(p+b)) :
    Trigger D L (x+p) x v (p+b) 0 := by
  unfold Trigger
  omega

theorem trigger_pass (wait : x+v = D)
    (carry : 209*K + 304*p + 231*x = 209*D) :
    Trigger D 0 x x v p K := by
  unfold Trigger
  omega

theorem trigger_marked (wait : x+v = D)
    (miss : Miss D L p b x) (mark : Mark D L z)
    (budget : Q+z ≤ p+2*x) :
    Trigger D L Q x v (p+b) 0 := by
  have gap := marked_gap miss mark
  unfold Trigger
  omega

/-- A trace may be listed in arbitrary order.  Pairing occurs through
    the equality of sums of incoming and outgoing reservation charges. -/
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

theorem terminal_entry (cap : 209*(L+Q) ≤ 231*D) :
    Correct ⟨D,L,Q,D,0,0,0⟩ := by
  simp [Correct, Trigger, cap]

def total (xs : List Entry) (f : Entry → Nat) := (xs.map f).sum

theorem sum_entries (xs : List Entry) (all : ∀ r ∈ xs, Correct r) :
    total xs Entry.cut + total xs Entry.wait = total xs Entry.life ∧
    209*(total xs Entry.debit+total xs Entry.charge+total xs Entry.wait) ≤
    231*total xs Entry.cut + 304*total xs Entry.nominal + 209*total xs Entry.credit := by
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
    209*(Q+V) ≤ 231*H + 304*N := by
  have sum := sum_entries xs all
  omega

theorem cost (nominal : N ≤ H) (service : H ≤ B₀+S)
    (physical : T ≤ B₀+S+H+V+Q)
    (localSum : 209*(Q+V) ≤ 231*H+304*N) :
    209*T ≤ 953*(B₀+S) := by omega

theorem unsmoothed (budget : 209*T ≤ 953*(B₀+S))
    (comparison : B₀+S ≤ B+R) : 209*T ≤ 953*(B+R) := by omega

theorem smoothed (budget : 209*T ≤ 953*(B₀+S))
    (comparison : 32768*(B₀+S) ≤ 32768*B+32769*R) :
    622592*T ≤ 2838987*(B+R) ∧ 25*T ≤ 114*(B+R) := by omega

theorem fractional {G J m r : Nat}
    (comparison : B₀+S+G ≤ B+R)
    (service : H ≤ B₀+S) (waits : V+B₀ ≤ H)
    (premium : m+r+J ≤ H+V)
    (physical : T ≤ B₀+m+H+V+r+J+G) :
    T+B₀ ≤ 4*H+G ∧ T ≤ 4*(B+R) := by omega

#print axioms pass_mark
#print axioms terminal_marked
#print axioms trigger_marked
#print axioms cancel
#print axioms smoothed
#print axioms fractional

end EscrowAudit
