import Std

/-! Independent accounting checks for FILTERED.md. Counts are naturals.
The collision experiment uses a key-difference bit string, and branches
on the next independent mask bit. No random-number API is axiomatized. -/
namespace FilterAudit

structure Row where
  offset : Nat
  key : Nat

def candidates (f : Nat → Nat) (key : Nat) (xs : List Row) :=
  xs.filter fun x => decide (f x.key = f key)

def eraseKey (key : Nat) (xs : List Row) :=
  xs.filter fun x => decide (x.key ≠ key)

theorem no_false_negative (f : Nat → Nat) (k : Nat) (xs : List Row) (x : Row)
    (eq : x.key = k) : x ∈ candidates f k xs ↔ x ∈ xs := by
  simp [candidates,eq]

theorem deletion_exact (f : Nat → Nat) (k : Nat) (xs : List Row) (x : Row) :
    x ∈ candidates f k (eraseKey k xs) ↔
    x ∈ candidates f k xs ∧ x.key ≠ k := by
  simp [candidates,eraseKey,and_assoc,and_comm,and_left_comm]

/-- Counts (zero, one) for parity against all masks, including a
zero mask. A zero difference bit doubles both counts. A nonzero bit
splits every continuation evenly. -/
def outcomes : List Bool → Nat × Nat
  | [] => (1,0)
  | false::xs => (2*(outcomes xs).1,2*(outcomes xs).2)
  | true::xs => ((outcomes xs).1+(outcomes xs).2,
                 (outcomes xs).1+(outcomes xs).2)

theorem masks_total (xs : List Bool) :
    (outcomes xs).1 + (outcomes xs).2 = 2^xs.length := by
  induction xs with
  | nil => simp [outcomes]
  | cons x xs ih =>
    cases x <;> simp only [outcomes,List.length_cons,Nat.pow_succ] <;> omega

theorem balanced (xs : List Bool) (ne : true ∈ xs) :
    (outcomes xs).1 = (outcomes xs).2 := by
  induction xs with
  | nil => simp at ne
  | cons x xs ih =>
    cases x with
    | false =>
      have pos : true ∈ xs := by simpa using ne
      simp [outcomes,ih pos]
    | true => rfl

theorem collision_count (xs : List Bool) (ne : true ∈ xs) (b : Nat) :
    2^b * (outcomes xs).1^b = (2^xs.length)^b := by
  have eq := balanced xs ne
  have allm := masks_total xs
  have h : 2 * (outcomes xs).1 = 2^xs.length := by omega
  rw [← Nat.mul_pow, h]

/-- For any finite audit use a common denominator such that the
budget at index j corresponds to eps/j. The local debit is at most
eps/(j*(j+1)), so its scaled value fits the step-wise decrease. -/
theorem budget_step {j a b cost total : Nat} (pos : 0 < j)
    (left : a*j = total) (right : b*(j+1) = total)
    (localBound : cost*j*(j+1) ≤ total) : cost + b ≤ a := by
  have h : (cost+b) * j * (j+1) ≤ a * j * (j+1) := by
    rw [Nat.add_mul, Nat.add_mul, left, Nat.mul_right_comm b j (j+1), right,
        Nat.mul_succ total j]
    omega
  exact Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_right h (by omega)) pos

theorem sum_concat (xs : List Nat) (x : Nat) : (xs ++ [x]).sum = xs.sum + x := by
  induction xs with
  | nil => simp
  | cons a as ih => simp [ih,Nat.add_assoc]

theorem budget_sum (allowance debit : Nat → Nat)
    (step : ∀ j, 0 < j → debit j + allowance (j+1) ≤ allowance j) (n : Nat) :
    ((List.range n).map (fun j => debit (j+1))).sum + allowance (n+1) ≤ allowance 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := step (n+1) (by omega)
    simp only [List.range_succ,List.map_append,List.map_cons,List.map_nil,
      sum_concat,List.sum_cons,List.sum_nil]
    omega

/-- Each node includes cumulative new batches, cumulative file
creations, live files, cumulative built rows, cumulative retired
rows and resident rows. No-op transfers need no movement. -/
inductive Flow : Nat → Nat → Nat → Nat → Nat → Nat → Prop
  | empty : Flow 0 0 0 0 0 0
  | input {m j f n r l q u v : Nat} (old : Flow m j f n r l)
      (files : q ≤ f) (rows : u ≤ l) :
      Flow (m+1) (j+1) (f-q+1) (n+v) (r+u) (l-u+v)
  | join {m j f n r l q u v : Nat} (old : Flow m j f n r l)
      (files : q ≤ f) (multiple : 2 ≤ q) (rows : u ≤ l) :
      Flow m (j+1) (f-q+1) (n+v) (r+u) (l-u+v)
  | discard {m j f n r l q u : Nat} (old : Flow m j f n r l)
      (files : q ≤ f) (rows : u ≤ l) :
      Flow m j (f-q) n (r+u) (l-u)

theorem file_ledger {m j f n r l : Nat} (run : Flow m j f n r l) :
    j+f ≤ 2*m ∧ r+l = n := by
  induction run <;> omega

inductive Events (rho : Nat) : Nat → Nat → Nat → Prop
  | empty : Events rho 0 0 0
  | positive {v f total w g : Nat} (old : Events rho v f total)
      (issued : rho ≤ w) (increase : g ≤ f+1) :
      Events rho (v+1) g (total+w)
  | zero {v f total g : Nat} (old : Events rho v f total)
      (decrease : g < f) : Events rho (v+1) g total

theorem event_ledger {rho v f total : Nat} (run : Events rho v f total) :
    (v+f)*rho ≤ 2*total := by
  induction run with
  | empty => simp
  | @positive v f total w g _ issued increase ih =>
    have q := Nat.mul_le_mul_right rho (show v+1+g ≤ (v+f)+2 by omega)
    rw [Nat.add_mul (v+f) 2] at q
    omega
  | @zero v f total g _ decrease ih =>
    exact Nat.le_trans (Nat.mul_le_mul_right rho (by omega)) ih

theorem charged_counts {rho opt minted copies retired fresh hits events files : Nat}
    (budget : minted ≤ opt) (output : copies*rho ≤ 4*minted)
    (scan : retired ≤ copies) (births : fresh*rho ≤ opt) (exactHit : hits ≤ fresh)
    (kinds : Events rho events files minted) :
    retired*rho ≤ 4*opt ∧ hits*rho ≤ opt ∧ events*rho ≤ 2*opt := by
  have h := event_ledger kinds
  rw [Nat.add_mul] at h
  have q := Nat.mul_le_mul_right rho scan
  have r := Nat.mul_le_mul_right rho exactHit
  omega

#print axioms FilterAudit.no_false_negative
#print axioms FilterAudit.deletion_exact
#print axioms FilterAudit.masks_total
#print axioms FilterAudit.balanced
#print axioms FilterAudit.collision_count
#print axioms FilterAudit.budget_step
#print axioms FilterAudit.budget_sum
#print axioms FilterAudit.file_ledger
#print axioms FilterAudit.event_ledger
#print axioms FilterAudit.charged_counts
end FilterAudit

