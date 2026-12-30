import StackJump

/-! Stream the same rational controller with a cached deadline stack.
When the grid is unchanged, the stack is passed through directly. -/
namespace Ticket.Machine.Stack
open Scale Raw.Fractional

theorem chunk_one : chunk 1 = id := by
  funext f
  simp [chunk]

theorem bank_one : bank 1 = id := by
  funext b
  simp [bank,chunk_one]

def regrid (k : Nat) (s : Deck) : Deck :=
  if k = 1 then s else fromList ((unpack s).map (bank k))

theorem regrid_same (s : Deck) : regrid 1 s = s := rfl

theorem regrid_eq (k : Nat) (s : Deck) :
    unpack (regrid k s) = (unpack s).map (bank k) := by
  by_cases unchanged : k = 1
  · simp [unchanged,regrid_same,bank_one]
  · rw [regrid,if_neg unchanged,unpack_list]

theorem regrid_ok (k : Nat) {s : Deck} (ok : Cached s) : Cached (regrid k s) := by
  rw [regrid]
  split
  · exact ok
  · exact fromList_ok _

structure Controller where
  seen : IDs
  grid : Nat
  stack : Deck
deriving Repr

def Controller.live (c : Controller) : Live := ⟨c.seen,c.grid,unpack c.stack⟩

def start : Controller := ⟨[],1,[]⟩

def Good (i : Nat) (c : Controller) := Cached c.stack ∧ LiveOrder i c.live

theorem start_good : Good 0 start := ⟨True.intro,Nat.zero_lt_one,nil_order _⟩

def next (c : Controller) (i : Nat) (fresh : IDs) (fees : Nat → Fee) : Controller :=
  let ids := c.seen ++ fresh
  let d := Nat.lcm c.grid (common (ids.map fees))
  let s := regrid (d/c.grid) c.stack
  ⟨ids,d,block (fun x => (fees x).units d) (i*d) fresh s d⟩

theorem next_eq {i : Nat} {c : Controller} (prev : Good i c)
    (fresh : IDs) (fees : Nat → Fee) :
    (next c i fresh fees).live = fastUpdate c.live i fresh fees ∧
    Good (i+1) (next c i fresh fees) := by
  let d := Nat.lcm c.grid (common ((c.seen ++ fresh).map fees))
  have pos : 0 < d := Nat.pos_of_ne_zero
    (Nat.lcm_ne_zero (Nat.ne_of_gt prev.2.1) (Nat.ne_of_gt (common_pos _)))
  have eq : c.grid*(d/c.grid) = d := Nat.mul_div_cancel' (Nat.dvd_lcm_left _ _)
  have kpos : 0 < d/c.grid := Nat.pos_of_ne_zero
    (Nat.ne_zero_of_mul_ne_zero_right (by rw [eq]; exact Nat.ne_of_gt pos))
  have ord : Ordered (i*d) (unpack (regrid (d/c.grid) c.stack)) := by
    have lifted : Ordered ((i*c.grid)*(d/c.grid)) ((unpack c.stack).map (bank (d/c.grid))) :=
      scale_order prev.2.2 kpos
    rw [Nat.mul_assoc,eq] at lifted
    rw [regrid_eq]
    exact lifted
  obtain ⟨matchStep,cache⟩ := block_eq (regrid_ok _ prev.1) ord
    (fun x => (fees x).units d) fresh d
  rw [regrid_eq] at matchStep
  have move : (next c i fresh fees).live = fastUpdate c.live i fresh fees :=
    congrArg (Live.mk (c.seen ++ fresh) d) matchStep
  refine ⟨move,cache,?_⟩
  rw [move]
  exact live_order prev.2 _ _

def consume (p : Tape) (i : Nat) (c : Controller) : List IDs → List Path.Frame
  | [] => []
  | fresh::xs =>
    let r := next c i fresh (p i)
    cover (unpack r.stack) :: consume p (i+1) r xs

def online (xs : List IDs) (p : Tape) := consume p 0 start xs

theorem consume_eq {i : Nat} {c : Controller} (prev : Good i c) (p : Tape) (xs : List IDs) :
    consume p i c xs = fastConsume p i c.live xs := by
  induction xs generalizing i c with
  | nil => rfl
  | cons fresh xs ih =>
    obtain ⟨move,good⟩ := next_eq prev fresh (p i)
    rw [consume,fastConsume,ih good,← move]
    rfl

theorem online_eq (xs : List IDs) (p : Tape) : online xs p = accelerated xs p :=
  consume_eq start_good p xs

theorem five {xs : List IDs} {p : Tape} (unique : Raw.valid xs) (fall : Decreasing xs p) :
    Raw.Competitive xs (Raw.dynamic xs (numerator p (resolution xs p))
      (fall_units fall (resolution_ok xs p))) (resolution xs p) (online xs p) := by
  rw [online_eq]
  exact accelerated_five unique fall

#print axioms next_eq
#print axioms online_eq
#print axioms five
end Ticket.Machine.Stack

