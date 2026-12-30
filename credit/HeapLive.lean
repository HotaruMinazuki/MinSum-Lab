import HeapScale

/-! An incremental rational controller using the heap-backed stack. -/
namespace Ticket.Machine.Leftist
open Raw.Fractional

structure Controller where
  seen : IDs
  grid : Nat
  stack : Deck
deriving Repr

def Controller.stackState (c : Controller) : Stack.Controller :=
  ⟨c.seen,c.grid,erase c.stack⟩

def start : Controller := ⟨[],1,[]⟩

structure Good (i : Nat) (c : Controller) : Prop where
  pos : 0 < c.grid
  well : Well (i*c.grid) c.stack
  holds : Holds c.seen (banks c.stack)

theorem start_good : Good 0 start := by
  exact ⟨Nat.zero_lt_one,⟨by intro x h; contradiction,True.intro,Stack.nil_order _⟩,
    ⟨by intro x h; contradiction,fun _ => Nat.le_refl _⟩⟩

def next (c : Controller) (i : Nat) (fresh : IDs) (fees : Nat → Fee) : Controller :=
  let ids := c.seen ++ fresh
  let d := Nat.lcm c.grid (common (ids.map fees))
  let s := regrid (d/c.grid) c.stack
  ⟨ids,d,block (fun x => (fees x).units d) (i*d) fresh s d⟩

theorem next_eq {i : Nat} {c : Controller} {fresh : IDs}
    (prev : Good i c) (nd : (c.seen ++ fresh).Nodup) (fees : Nat → Fee) :
    (next c i fresh fees).stackState = Stack.next c.stackState i fresh fees ∧
      Good (i+1) (next c i fresh fees) := by
  let d := Nat.lcm c.grid (common ((c.seen ++ fresh).map fees))
  have pos : 0 < d := Nat.pos_of_ne_zero
    (Nat.lcm_ne_zero (Nat.ne_of_gt prev.pos) (Nat.ne_of_gt (common_pos _)))
  have eq : c.grid*(d/c.grid) = d := Nat.mul_div_cancel' (Nat.dvd_lcm_left _ _)
  have kpos : 0 < d/c.grid := Nat.pos_of_ne_zero
    (Nat.ne_zero_of_mul_ne_zero_right (by rw [eq]; exact Nat.ne_of_gt pos))
  have grid := regrid_valid kpos prev.well
  rw [Nat.mul_assoc,eq] at grid
  have support := regrid_holds kpos prev.well.valid prev.holds
  obtain ⟨step,ok,hold⟩ := block_eq grid support nd (fun x => (fees x).units d) pos
  rw [(regrid_eq kpos prev.well.valid).2] at step
  rw [← Nat.succ_mul] at ok
  exact ⟨congrArg (Stack.Controller.mk (c.seen ++ fresh) d) step,pos,ok,hold⟩

def frames (p : Tape) (i : Nat) (c : Controller) : List IDs → List Path.Frame
  | [] => []
  | fresh::xs =>
    let r := next c i fresh (p i)
    cover (banks r.stack) :: frames p (i+1) r xs

def online (xs : List IDs) (p : Tape) := frames p 0 start xs

theorem split_ids {u f : IDs} {xs : List IDs} (nd : (u ++ (f::xs).flatten).Nodup) :
    (u ++ f).Nodup ∧ ((u ++ f) ++ xs.flatten).Nodup := by
  rw [List.flatten_cons,← List.append_assoc] at nd
  exact ⟨(List.pairwise_append.mp nd).1,nd⟩

theorem frames_eq {i : Nat} {c : Controller} {xs : List IDs}
    (prev : Good i c) (nd : (c.seen ++ xs.flatten).Nodup) (p : Tape) :
    frames p i c xs = Stack.consume p i c.stackState xs := by
  induction xs generalizing i c with
  | nil => rfl
  | cons fresh xs ih =>
    obtain ⟨now,tail⟩ := split_ids nd
    obtain ⟨eq,good⟩ := next_eq prev now (p i)
    rw [frames,Stack.consume,ih good tail,← eq]
    rfl

theorem online_eq {xs : List IDs} (valid : Raw.valid xs) (p : Tape) :
    online xs p = Stack.online xs p := frames_eq start_good valid p

theorem five {xs : List IDs} {p : Tape} (unique : Raw.valid xs) (fall : Decreasing xs p) :
    Raw.Competitive xs (Raw.dynamic xs (numerator p (resolution xs p))
      (fall_units fall (resolution_ok xs p))) (resolution xs p) (online xs p) := by
  rw [online_eq unique]
  exact Stack.five unique fall

#print axioms next_eq
#print axioms online_eq
#print axioms five
end Ticket.Machine.Leftist

