import Rotation

/-! An executable acceleration for one constant-price block. Each chosen
jump carries an exact-state equality and a proof of strict progress.
The extracted program computes the jumps without evaluating those proofs. -/
namespace Ticket.Machine.Jump
open Scale

structure Move (p : Nat → Nat) (t : Nat) (bs : List Bank) (n : Nat) where
  ticks : Nat
  after : List Bank
  progress : 0 < ticks
  bound : ticks ≤ n
  exactState : blankRun p t bs ticks = after

def once (p : Nat → Nat) (t : Nat) (bs : List Bank) (n : Nat) (more : 0 < n) :
    Move p t bs n :=
  ⟨1,execute t p [] bs,Nat.zero_lt_one,more,rfl⟩

def turn (p : Nat → Nat) (t : Nat) (b : Bank) (rest : List Bank)
    (n : Nat) (more : 0 < n) : Move p t (b::rest) n :=
  if ready : b.root.due ≤ t ∧ b.rest = [] then
    let d := span t n rest
    if isolated : 0 < d then
      let w := total p b.main.xs
      if zero : w = 0 then
        ⟨d,archive (t+d) b.main.xs rest,isolated,span_le _ _ _,
          archive_run ready.1 ready.2 zero isolated (span_quiet isolated)⟩
      else
        let count := (d-1)/w
        if many : 0 < count then
          have pos : 0 < w := Nat.pos_of_ne_zero zero
          have within : count*w ≤ d-1 := Nat.div_mul_le_self _ _
          have fits : count*w ≤ n := Nat.le_trans within
            (Nat.le_trans (Nat.sub_le _ _) (span_le t n rest))
          have quiet : Quiet (t+count*w+1) rest :=
            weaken (span_quiet isolated) (by change t+count*w+1 ≤ t+d; omega)
          ⟨count*w,single b.main.xs w (t+count*w)::rest,Nat.mul_pos many pos,fits,
            rotations ready.1 ready.2 rfl pos many quiet⟩
        else once p t (b::rest) n more
    else once p t (b::rest) n more
  else once p t (b::rest) n more

def choose (p : Nat → Nat) (t n : Nat) (more : 0 < n) (bs : List Bank) :
    Move p t bs n :=
  if sleep : 0 < span t n bs then
    ⟨span t n bs,bs,sleep,span_le _ _ _,asleep p (span_quiet sleep)⟩
  else match bs with
    | [] => once p t [] n more
    | b::rest => turn p t b rest n more

theorem shrink {p : Nat → Nat} {t n : Nat} {bs : List Bank} (m : Move p t bs n) :
    n-m.ticks < n := by
  have := m.progress
  have := m.bound
  omega

def fast (p : Nat → Nat) (t : Nat) (bs : List Bank) (n : Nat) : List Bank :=
  if more : 0 < n then
    let m := choose p t n more bs
    fast p (t+m.ticks) m.after (n-m.ticks)
  else bs
termination_by n
decreasing_by exact shrink _

theorem fast_eq (p : Nat → Nat) (t : Nat) (bs : List Bank) (n : Nat) :
    fast p t bs n = blankRun p t bs n := by
  induction n using Nat.strongRecOn generalizing t bs with
  | ind n ih =>
    rw [fast]
    split
    · next more =>
      let m := choose p t n more bs
      change fast p (t+m.ticks) m.after (n-m.ticks) = _
      rw [ih _ (shrink m)]
      have join := blank_add p t bs m.ticks (n-m.ticks)
      rw [Nat.add_sub_of_le m.bound,m.exactState] at join
      exact join.symm
    · next no =>
      have eq : n = 0 := by omega
      subst n
      rfl

/-- The incoming batch is always handled before jumps are attempted. -/
def segment (p : Nat → Nat) (t : Nat) (fresh : IDs) (bs : List Bank) : Nat → List Bank
  | 0 => bs
  | n+1 => fast p (t+1) (execute t p fresh bs) n

theorem segment_eq (p : Nat → Nat) (t : Nat) (fresh : IDs) (bs : List Bank) (n : Nat) :
    segment p t fresh bs n =
      finish (fun _ => p) (fun j => if j = t then fresh else []) t bs n := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [segment,fast_eq,finish,if_pos rfl]
    apply finish_seen
    intro j lo _
    exact ⟨rfl,(if_neg (show j ≠ t by omega)).symm⟩

#print axioms rotations
#print axioms archive_run
#print axioms fast_eq
#print axioms segment_eq
end Ticket.Machine.Jump

