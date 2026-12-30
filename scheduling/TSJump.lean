import TSBoundary

/-! Event stepping. At a silent interval, the next live clock can be
    found directly. The fuel bound controls recursion only and is not
    iterated through when there are no interior appointments. -/
namespace Ticket.Threshold.Cursor
open Machine Machine.Raw

def target (t last : Nat) (ps : List Pool) :=
  match order ps with
  | [] => last
  | p::_ => min last (max t p.wake)

def rush (last t : Nat) (s : Store) : Nat → Store
  | 0 => s
  | n+1 =>
    let j := target t last s.pools
    if j<last then rush last (j+1) (advance (fun _ => 0) j [] s).store n
    else s

def step (w : Nat → Nat) (i q : Nat) (b : IDs) (s : Store) :=
  let u := (advance w (i*q) b s).store
  rush ((i+1)*q) (i*q+1) u (q-1)

variable {last t n q : Nat} {ps : List Pool} {ins : Nat → IDs} {w : Nat → Nat}

theorem aim (le : t≤last) (ps : List Pool) :
    t≤target t last ps ∧ target t last ps≤last ∧
      (t=target t last ps ∨ Dilate.Quiet (target t last ps) ps) := by
  unfold target
  cases eq : order ps with
  | nil =>
    have empty := order_nil eq
    simp [empty,Dilate.Quiet,le]
  | cons p tail =>
    obtain ⟨perm,first⟩ := order_cons eq
    dsimp only
    refine ⟨Nat.le_min.mpr ⟨le,Nat.le_max_left _ _⟩,Nat.min_le_left _ _,?_⟩
    by_cases early : p.wake≤t
    · left
      rw [Nat.max_eq_left early,Nat.min_eq_right le]
    right
    have bound : min last (max t p.wake) ≤ p.wake := by
      rw [Nat.max_eq_right (Nat.le_of_not_ge early)]
      exact Nat.min_le_right _ _
    intro q hq
    rcases List.mem_cons.mp (perm.mem_iff.mp hq) with rfl|mem
    · exact bound
    · exact Nat.le_trans bound (first _ mem).1

theorem rush_eq (s : Store) (le : t≤last) (fuel : last≤t+n)
    (silent : ∀ j, t≤j → j<last → ins j=[]) :
    rush last t s n = finish w ins t s (last-t) := by
  induction n generalizing t s with
  | zero => rw [show last-t=0 by omega]; rfl
  | succ n ih =>
    let j := target t last s.pools
    obtain ⟨low,high,still⟩ := aim le s.pools
    change t≤j at low
    change j≤last at high
    have jump : finish w ins t s (j-t)=s := by
      rcases still with same|later
      · rw [show j-t=0 by unfold j; omega]; rfl
      · apply quiet_finish
        · rw [Nat.add_sub_of_le low]
          exact later
        · exact fun a lo hi => silent a lo (by omega)
    rw [show last-t=(j-t)+(last-j) by omega,finish_add,jump,Nat.add_sub_of_le low,rush]
    split
    · rename_i available
      change j<last at available
      rw [show last-j=(last-(j+1))+1 by omega,finish,silent j low available,
        same_advance (w:=w) (v:=fun _ => 0) (b:=[]) (by simp)]
      exact ih _ (by omega) (by omega) (fun a lo hi => silent a (by omega) hi)
    · rename_i final
      change ¬j<last at final
      rw [show last-j=0 by omega]
      rfl

theorem step_eq (w : Nat → Nat) (i : Nat) (ins : Nat → IDs) (s : Store) (pos : 0<q) :
    step w i q (ins i) s=finish w (expand q ins) (i*q) s q := by
  let st := (advance w (i*q) (ins i) s).store
  have silent : ∀ j, i*q+1≤j → j<(i+1)*q → expand q ins j=[] := by
    intro j lo hi
    exact if_neg (Scale.interior pos lo hi).2
  have jump := rush_eq (w:=w) (n:=q-1) st
    (show i*q+1≤(i+1)*q by rw [Nat.succ_mul]; omega)
    (by rw [Nat.succ_mul]; omega) silent
  have batch : expand q ins (i*q)=ins i := by
    rw [expand,Nat.mul_mod_left,if_pos rfl,Nat.mul_div_cancel _ pos]
  have plus : finish w (expand q ins) (i*q) s q =
      finish w (expand q ins) (i*q) s ((q-1)+1) := congrArg _ (by omega)
  rw [plus,finish,batch]
  rw [show (i+1)*q-(i*q+1)=q-1 by rw [Nat.succ_mul]; omega] at jump
  exact jump

theorem step_point (w : Nat → Nat) (i : Nat) (xs : List IDs) (pos : 0<q) :
    step w i q (Raw.get xs i) (point xs w q i)=point xs w q (i+1) := by
  rw [step_eq w i (Raw.get xs) _ pos,point,point,Nat.succ_mul,finish_add,Nat.zero_add]

#print axioms rush_eq
#print axioms step_point
end Ticket.Threshold.Cursor
