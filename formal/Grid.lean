import Tick
import Snapshot

namespace Ticket.Machine

/-- Batches contain each version once, at its birth, possibly no versions. -/
def Batches (p : Path.Input) (ins : Nat → IDs) :=
  ∀ i, i < p.steps → ∀ x, (ins i).count x = if p.born x = i then 1 else 0

def expand (q : Nat) (ins : Nat → IDs) (t : Nat) : IDs :=
  if t%q = 0 then ins (t/q) else []

theorem grid_input {q : Nat} {p : Path.Input} {ins : Nat → IDs} (pos : 0 < q)
    (feed : Batches p ins) (t : Nat) (stop : t < (p.grid q pos).horizon) :
    Arrival (p.grid q pos) t (expand q ins t) := by
  have bound : t/q < p.steps := (Nat.div_lt_iff_lt_mul pos).mpr stop
  intro x
  have born_eq : (p.grid q pos).born x = p.born x*q := rfl
  rw [born_eq,expand]
  by_cases entry : t % q = 0
  · rw [if_pos entry, feed _ bound]
    have eq : p.born x*q = t ↔ p.born x = t/q := by
      constructor
      · intro h
        rw [← h,Nat.mul_div_cancel _ pos]
      · intro h
        rw [h, Nat.mul_comm]
        have full := Nat.mod_add_div t q
        omega
    simp only [eq]
  · have no : p.born x*q ≠ t := by
      intro h
      rw [← h,Nat.mul_mod_left] at entry
      contradiction
    rw [if_neg entry,if_neg no,List.count_nil]

/-- No intra-step input. The numerical value of the time grid and the
total number of requests are not passed to the controller. -/
def Silent (q : Nat) (ins : Nat → IDs) :=
  ∀ t, t%q ≠ 0 → ins t = []

theorem expanded_silent (q : Nat) (ins : Nat → IDs) : Silent q (expand q ins) :=
  fun _ h => if_neg h

/-- A streaming run, with n only used for taking a finite prefix.
'execute' gets current prices, versions, step number and its previous state. -/
def run (price : Nat → Nat → Nat) (ins : Nat → IDs)
    (t : Nat) (bs : List Bank) : Nat → List Path.Frame
  | 0 => []
  | n+1 =>
    let next := execute t (price t) (ins t) bs
    cover next :: run price ins (t+1) next n

@[simp] theorem run_length (price : Nat → Nat → Nat) (ins : Nat → IDs)
    (t : Nat) (bs : List Bank) (n : Nat) : (run price ins t bs n).length = n := by
  induction n generalizing t bs with
  | zero => rfl
  | succ n ih => simp [run,ih]

theorem causal {p r : Nat → Nat → Nat} {xs ys : Nat → IDs} {t n : Nat}
    (seen : ∀ j, t ≤ j → j < t+n → p j = r j ∧ xs j = ys j)
    {k : Nat} (longer : n ≤ k) (bs : List Bank) :
    (run r ys t bs k).take n = run p xs t bs n := by
  induction n generalizing t k bs with
  | zero => simp [run]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨pr,arr⟩ := seen t (Nat.le_refl _) (by omega)
      rw [run,run,List.take_succ_cons,← pr,← arr]
      exact congrArg (List.cons _) (ih (fun j lo hi => seen j (by omega) (by omega))
        (by omega) _)

/-- Steps whose initial tick is not divisible by q have no fresh batch. -/
def Contracts (q : Nat) : Nat → Path.Frame → List Path.Frame → Prop
  | _, _, [] => True
  | t, prev, c::cs =>
      (t%q ≠ 0 → c.length ≤ prev.length) ∧ Contracts q (t+1) c cs

theorem contracts_get {q t : Nat} {prev : Path.Frame} {cs : List Path.Frame}
    (down : Contracts q t prev cs) (j : Nat) (h : j+1 < cs.length)
    (no : (t+(j+1))%q ≠ 0) :
    (Path.view cs (j+1)).length ≤ (Path.view cs j).length := by
  induction cs generalizing t prev j with
  | nil => contradiction
  | cons c cs ih =>
    rw [Contracts] at down
    rw [List.length_cons] at h
    cases j with
    | zero =>
      cases cs with
      | nil => simp at h
      | cons y ys =>
        have tail := down.2
        rw [Contracts] at tail
        exact tail.1 no
    | succ j =>
      rw [Path.view_succ, Path.view_succ]
      exact ih down.2 j (by omega) (by rw [show t+1+(j+1)=t+(j+1+1) by omega]; exact no)

theorem contracts_intra {q : Nat} {cs : List Path.Frame} (down : Contracts q 0 [] cs) :
    Path.Within q cs := by
  intro j hj off
  exact contracts_get down j hj (by simpa using off)

end Ticket.Machine
