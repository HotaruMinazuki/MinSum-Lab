import Meter

/-! Count one round for a tick with the current batch and one for each
call to 'choose' in the remainder of the step. This is a count of control
rounds, not an assertion of constant CPU time per round. -/
namespace Ticket.Machine.Jump
open Scale

/-- Same transitions as 'fast', additionally accumulating the exact
number of control rounds. The final timer is an accumulator. -/
def measured (p : Nat → Nat) (t : Nat) (bs : List Bank) (n used : Nat) :
    List Bank × Nat :=
  if more : 0 < n then
    let m := choose p t n more bs
    measured p (t+m.ticks) m.after (n-m.ticks) (used+1)
  else (bs,used)
termination_by n
decreasing_by exact shrink _

theorem measured_eq (p : Nat → Nat) (t : Nat) (bs : List Bank) (n used : Nat) :
    measured p t bs n used = (fast p t bs n,used + jumps p t bs n) := by
  induction n using Nat.strongRecOn generalizing t bs used with
  | ind n ih =>
    rw [measured,fast,jumps]
    by_cases more : 0 < n
    · let m := choose p t n more bs
      rw [dif_pos more,dif_pos more,dif_pos more]
      exact (ih _ (shrink m) _ _ _).trans (by rw [Nat.add_assoc])
    · simp [more]

def timedSegment (p : Nat → Nat) (t : Nat) (fresh : IDs) (bs : List Bank) :
    Nat → List Bank × Nat
  | 0 => (bs,0)
  | n+1 => measured p (t+1) (execute t p fresh bs) n 1

theorem timedSegment_eq (p : Nat → Nat) (t : Nat) (fresh : IDs) (bs : List Bank)
    (n : Nat) : (timedSegment p t fresh bs n).1 = segment p t fresh bs n := by
  cases n with
  | zero => rfl
  | succ n => rw [timedSegment,measured_eq]; rfl

theorem initial_bound (p : Nat → Nat) (t : Nat) (fresh : IDs) (bs : List Bank) :
    rank (execute t p fresh bs) ≤ rank bs + 2*ticket fresh := by
  by_cases none : fresh = []
  · subst fresh
    have zero : ticket ([] : IDs) = 0 := rfl
    rw [zero,Nat.mul_zero,Nat.add_zero]
    by_cases sl : Quiet (t+1) bs
    · have keep : execute t p [] bs = bs := by
        rw [execute,quiet_take sl (Nat.lt_succ_self t)]
        rfl
      rw [keep]
      exact Nat.le_refl _
    · exact busy_rank p sl
  · rw [ticket,if_neg none,Nat.mul_one]
    exact execute_rank _ _ _ _

theorem timedSegment_bound (p : Nat → Nat) (t : Nat) (fresh : IDs) (bs : List Bank)
    (n : Nat) :
    let r := timedSegment p t fresh bs n
    r.2 + 7*rank r.1 ≤ 7*rank bs + 8 + 14*ticket fresh := by
  cases n with
  | zero => simp [timedSegment]; omega
  | succ n =>
    simp only [timedSegment,measured_eq]
    have jumped := jumps_bound p (t+1) (execute t p fresh bs) n
    have freshBound := initial_bound p t fresh bs
    omega

end Ticket.Machine.Jump

namespace Ticket.Machine.Raw.Fractional
open Scale Jump

def timedUpdate (c : Live) (i : Nat) (fresh : IDs) (fees : Nat → Fee) : Live × Nat :=
  let ids := c.seen ++ fresh
  let d := Nat.lcm c.grid (common (ids.map fees))
  let bs := c.pools.map (bank (d/c.grid))
  let r := timedSegment (fun x => (fees x).units d) (i*d) fresh bs d
  (⟨ids,d,r.1⟩,r.2)

theorem timedUpdate_eq (c : Live) (i : Nat) (fresh : IDs) (fees : Nat → Fee) :
    (timedUpdate c i fresh fees).1 = fastUpdate c i fresh fees := by
  simp only [timedUpdate,fastUpdate,timedSegment_eq]

theorem timedUpdate_bound (c : Live) (i : Nat) (fresh : IDs) (fees : Nat → Fee) :
    let r := timedUpdate c i fresh fees
    r.2 + 7*rank r.1.pools ≤ 7*rank c.pools + 8 + 14*ticket fresh := by
  let d := Nat.lcm c.grid (common ((c.seen ++ fresh).map fees))
  let p := fun x => (fees x).units d
  have h := timedSegment_bound p (i*d) fresh (c.pools.map (bank (d/c.grid))) d
  simp only [rank_map] at h
  exact h

structure MeasuredRun where
  output : List Path.Frame
  final : Live
  rounds : Nat
deriving Repr

def measure (p : Tape) (i : Nat) (c : Live) : List IDs → MeasuredRun
  | [] => ⟨[],c,0⟩
  | fresh::xs =>
    let h := timedUpdate c i fresh (p i)
    let tail := measure p (i+1) h.1 xs
    ⟨cover h.1.pools :: tail.output,tail.final,h.2 + tail.rounds⟩

def timed (xs : List IDs) (p : Tape) := measure p 0 empty xs

theorem measure_eq (p : Tape) (i : Nat) (c : Live) (xs : List IDs) :
    (measure p i c xs).output = fastConsume p i c xs := by
  induction xs generalizing i c with
  | nil => rfl
  | cons f xs ih => simp only [measure,fastConsume,timedUpdate_eq,ih]

theorem measure_bound (p : Tape) (i : Nat) (c : Live) (xs : List IDs) :
    let r := measure p i c xs
    r.rounds + 7*rank r.final.pools ≤ 7*rank c.pools + 8*xs.length + 14*total ticket xs := by
  induction xs generalizing i c with
  | nil => simp [measure]
  | cons f xs ih =>
    have first := timedUpdate_bound c i f (p i)
    have tail := ih (i+1) (timedUpdate c i f (p i)).1
    simp only [measure,List.length_cons,total_cons]
    omega

theorem timed_eq (xs : List IDs) (p : Tape) :
    (timed xs p).output = accelerated xs p := measure_eq _ _ _ _

theorem timed_bound (xs : List IDs) (p : Tape) :
    (timed xs p).rounds + 7*rank (timed xs p).final.pools ≤
      8*xs.length + 14*total ticket xs := by
  have zero : rank empty.pools = 0 := rfl
  have h := measure_bound p 0 empty xs
  simp only [zero,Nat.mul_zero,Nat.zero_add] at h
  exact h

theorem batches_bound (xs : List IDs) :
    total ticket xs ≤ xs.length ∧ total ticket xs ≤ xs.flatten.length := by
  induction xs with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons f xs ih =>
    rw [total_cons,List.length_cons,List.flatten_cons,List.length_append,ticket]
    by_cases empty : f = []
    · rw [if_pos empty]
      constructor <;> omega
    · have := List.length_pos_iff.mpr empty
      rw [if_neg empty]
      constructor <;> omega

theorem linear_rounds (xs : List IDs) (p : Tape) :
    (timed xs p).rounds ≤ 22*xs.length ∧
    (timed xs p).rounds ≤ 8*xs.length + 14*xs.flatten.length := by
  have h := timed_bound xs p
  have m := batches_bound xs
  constructor <;> omega

theorem timed_five {xs : List IDs} {p : Tape}
    (unique : valid xs) (fall : Decreasing xs p) :
    Competitive xs (dynamic xs (numerator p (resolution xs p))
      (fall_units fall (resolution_ok xs p))) (resolution xs p) (timed xs p).output := by
  rw [timed_eq]
  exact accelerated_five unique fall

#print axioms measured_eq
#print axioms timed_eq
#print axioms timed_bound
#print axioms linear_rounds
#print axioms timed_five
end Ticket.Machine.Raw.Fractional

