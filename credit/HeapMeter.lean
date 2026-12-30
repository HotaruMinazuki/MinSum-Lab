import HeapWork

/-! Count calls to leftist meld from the control path, leaving explicit
output enumeration and quote handling outside this accounting. The audit
follows the same representative ticks and the same clock changes. -/
namespace Ticket.Machine.Leftist.Cost
open Leftist

def rotateCalls (p : Nat → Nat) (t n : Nat) (h : Cell) (s : Deck) :=
  if h.pool.root.due ≤ t ∧ clear h.pool.rest then
    let d := window t n s
    if 0 < d then
      let w := total p h.pool.main.xs
      if w = 0 then 0
      else if 0 < (d-1)/w then 0 else updateCalls t p [] (h::s)
    else updateCalls t p [] (h::s)
  else updateCalls t p [] (h::s)

def pickCalls (p : Nat → Nat) (t n : Nat) (s : Deck) :=
  if 0 < window t n s then 0
  else match s with
    | [] => updateCalls t p [] []
    | h::rest => rotateCalls p t n h rest

theorem pick_le (p : Nat → Nat) (t n : Nat) (s : Deck) :
    pickCalls p t n s ≤ updateCalls t p [] s := by
  unfold pickCalls
  split
  · exact Nat.zero_le _
  · cases s with
    | nil => exact Nat.le_refl _
    | cons h s =>
      dsimp only
      simp only [rotateCalls]
      repeat' first | exact Nat.le_refl _ | exact Nat.zero_le _ | split

theorem event_bound {s : Deck} {t : Nat} {fresh : IDs} (good : Well t s)
    (clean : Ready fresh (banks s)) (p : Nat → Nat) :
    updateCalls t p fresh s + 3*Jump.rank (execute t p fresh (banks s)) ≤
      3*Jump.rank (banks s) + 3 + 4*ticket fresh := by
  have h := event_cost good clean p
  have touches := Jump.touches_bound t p fresh (banks s)
  have structureFee := Jump.changes_bound t p fresh (banks s)
  omega

def skipCalls (p : Nat → Nat) (t : Nat) (s : Deck) (n : Nat) : Nat :=
  if more : 0 < n then
    let h := pick p t n more s
    pickCalls p t n s + skipCalls p (t+h.ticks) h.after (n-h.ticks)
  else 0
termination_by n
decreasing_by
  have shrinks (v : Hop n) : n-v.ticks < n := by
    have := v.pos
    have := v.cap
    omega
  exact shrinks _

theorem skip_bound {s : Deck} {t : Nat} {u : IDs}
    (good : Well t s) (prev : Holds u (banks s)) (nd : u.Nodup)
    (p : Nat → Nat) (n : Nat) :
    skipCalls p t s n + 3*Jump.rank (Jump.fast p t (banks s) n) ≤
      3*Jump.rank (banks s) + 3*Jump.jumps p t (banks s) n := by
  induction n using Nat.strongRecOn generalizing s t with
  | ind n ih =>
    rw [skipCalls,Jump.fast,Jump.jumps]
    by_cases more : 0 < n
    · rw [dif_pos more,dif_pos more,dif_pos more]
      let a := pick p t n more s
      let z := Stack.pick p t n more (erase s)
      let m := Jump.choose p t n more (banks s)
      have clean := no_batch prev nd
      have first : EqualHop a z := pick_eq good clean p more
      have second : Stack.Agrees z m := Stack.pick_eq good.cache good.order p more
      have length : a.ticks = m.ticks := first.1.trans second.1
      have state : banks a.after = m.after := by rw [banks,first.2.1,second.2.1]
      obtain ⟨valid,ids⟩ := pick_state good prev nd p more
      have fewer : n-a.ticks < n := by have := a.pos; omega
      have result := ih _ fewer valid ids
      change skipCalls p (t+a.ticks) a.after (n-a.ticks) +
          3*Jump.rank (Jump.fast p (t+a.ticks) (banks a.after) (n-a.ticks)) ≤
        3*Jump.rank (banks a.after) + 3*Jump.jumps p (t+a.ticks) (banks a.after) (n-a.ticks)
        at result
      rw [state,length] at result
      have cap := Jump.move_rank m
      have low := event_bound good clean p
      rw [show ticket ([] : IDs) = 0 by rfl] at low
      have firstCost := pick_le p t n s
      change pickCalls p t n s + skipCalls p (t+a.ticks) a.after (n-a.ticks) +
          3*Jump.rank (Jump.fast p (t+m.ticks) m.after (n-m.ticks)) ≤
        3*Jump.rank (banks s) + 3*(1+Jump.jumps p (t+m.ticks) m.after (n-m.ticks))
      rw [length]
      omega
    · simp [more]

def blockCalls (p : Nat → Nat) (t : Nat) (fresh : IDs) (s : Deck) : Nat → Nat
  | 0 => 0
  | n+1 => updateCalls t p fresh s + skipCalls p (t+1) (update t p fresh s) n

theorem block_bound {s : Deck} {t : Nat} {u fresh : IDs}
    (good : Well t s) (prev : Holds u (banks s)) (nd : (u ++ fresh).Nodup)
    (p : Nat → Nat) (n : Nat) :
    let r := Jump.timedSegment p t fresh (banks s) n
    blockCalls p t fresh s n + 3*Jump.rank r.1 ≤
      3*Jump.rank (banks s) + 3*r.2 + 4*ticket fresh := by
  cases n with
  | zero => simp [Jump.timedSegment,blockCalls]
  | succ n =>
    let next := update t p fresh s
    have clean := ready prev nd
    obtain ⟨eq,ok⟩ := update_eq good clean p
    have ids : banks next = execute t p fresh (banks s) := by
      rw [banks,show erase next = Stack.update t p fresh (erase s) from eq,
        Stack.update_eq good.cache good.order]
      rfl
    have held : Holds (u ++ fresh) (banks next) := by
      rw [ids]; exact execute_holds prev _ _ _
    have rest := skip_bound ok held nd p n
    rw [show banks (update t p fresh s) = _ from ids] at rest
    have first := event_bound good clean p
    simp only [Jump.timedSegment,Jump.measured_eq,blockCalls]
    omega


open Raw.Fractional

def nextCalls (c : Controller) (i : Nat) (fresh : IDs) (fees : Nat → Fee) :=
  let d := Nat.lcm c.grid (common ((c.seen ++ fresh).map fees))
  blockCalls (fun x => (fees x).units d) (i*d) fresh (regrid (d/c.grid) c.stack) d

theorem next_bound {c : Controller} {i : Nat} {fresh : IDs}
    (good : Good i c) (nd : (c.seen ++ fresh).Nodup) (fees : Nat → Fee) :
    let r := timedUpdate c.stackState.live i fresh fees
    nextCalls c i fresh fees + 3*Jump.rank r.1.pools ≤
      3*Jump.rank (banks c.stack) + 3*r.2 + 4*ticket fresh := by
  let d := Nat.lcm c.grid (common ((c.seen ++ fresh).map fees))
  have pos : 0 < d := Nat.pos_of_ne_zero
    (Nat.lcm_ne_zero (Nat.ne_of_gt good.pos) (Nat.ne_of_gt (common_pos _)))
  have eq : c.grid*(d/c.grid) = d := Nat.mul_div_cancel' (Nat.dvd_lcm_left _ _)
  have kpos : 0 < d/c.grid := Nat.pos_of_ne_zero
    (Nat.ne_zero_of_mul_ne_zero_right (by rw [eq]; exact Nat.ne_of_gt pos))
  have grid := regrid_valid kpos good.well
  rw [Nat.mul_assoc,eq] at grid
  have prev := regrid_holds kpos good.well.valid good.holds
  have cap := block_bound grid prev nd (fun x => (fees x).units d) d
  have view : banks (regrid (d/c.grid) c.stack) =
      (banks c.stack).map (Scale.bank (d/c.grid)) := by
    rw [banks,(regrid_eq kpos good.well.valid).2,Stack.regrid_eq]
    rfl
  simp only [view,Jump.rank_map] at cap
  exact cap

theorem next_match {c : Controller} {i : Nat} {fresh : IDs}
    (good : Good i c) (nd : (c.seen ++ fresh).Nodup) (fees : Nat → Fee) :
    (next c i fresh fees).stackState.live = (timedUpdate c.stackState.live i fresh fees).1 := by
  have ord : Stack.Good i c.stackState :=
    ⟨good.well.cache,good.pos,good.well.order⟩
  rw [(next_eq good nd fees).1,(Stack.next_eq ord fresh fees).1,timedUpdate_eq]

def audit (p : Tape) (i : Nat) (c : Controller) : List IDs → Nat
  | [] => 0
  | fresh::xs =>
    nextCalls c i fresh (p i) + audit p (i+1) (next c i fresh (p i)) xs

theorem audit_bound {c : Controller} {i : Nat} {xs : List IDs}
    (good : Good i c) (nd : (c.seen ++ xs.flatten).Nodup) (p : Tape) :
    let r := measure p i c.stackState.live xs
    audit p i c xs + 3*Jump.rank r.final.pools ≤
      3*Jump.rank (banks c.stack) + 3*r.rounds + 4*total ticket xs := by
  induction xs generalizing c i with
  | nil => simp [audit,Raw.Fractional.measure,Controller.stackState,Stack.Controller.live,banks]
  | cons fresh xs ih =>
    obtain ⟨now,tail⟩ := split_ids nd
    have first := next_bound good now (p i)
    have nextOk := (next_eq good now (p i)).2
    have rest := ih nextOk tail
    let new := next c i fresh (p i)
    let step := timedUpdate c.stackState.live i fresh (p i)
    have after : new.stackState.live = step.1 := next_match good now (p i)
    have same : banks new.stack = step.1.pools := congrArg Live.pools after
    dsimp only at first rest
    change audit p (i+1) new xs +
      3*Jump.rank (measure p (i+1) new.stackState.live xs).final.pools ≤
      3*Jump.rank (banks new.stack) + 3*(measure p (i+1) new.stackState.live xs).rounds +
        4*total ticket xs at rest
    rw [same,after] at rest
    change nextCalls c i fresh (p i) + 3*Jump.rank step.1.pools ≤
      3*Jump.rank (banks c.stack) + 3*step.2 + 4*ticket fresh at first
    change nextCalls c i fresh (p i) + audit p (i+1) new xs +
      3*Jump.rank (measure p (i+1) step.1 xs).final.pools ≤
      3*Jump.rank (banks c.stack) + 3*(step.2 + (measure p (i+1) step.1 xs).rounds) +
        4*total ticket (fresh::xs)
    rw [total_cons]
    omega

def melds (xs : List IDs) (p : Tape) := audit p 0 start xs

theorem meld_bound {xs : List IDs} (valid : Raw.valid xs) (p : Tape) :
    melds xs p + 3*Jump.rank (timed xs p).final.pools ≤
      3*(timed xs p).rounds + 4*total ticket xs := by
  have h := audit_bound (xs:=xs) start_good valid p
  have zero : Jump.rank (banks start.stack) = 0 := rfl
  simp only [zero,Nat.mul_zero,Nat.zero_add] at h
  exact h

theorem linear_melds {xs : List IDs} (valid : Raw.valid xs) (p : Tape) :
    melds xs p ≤ 24*xs.length + 46*total ticket xs ∧ melds xs p ≤ 70*xs.length := by
  have m := meld_bound valid p
  have r := timed_bound xs p
  have n := (batches_bound xs).1
  constructor <;> omega

#print axioms next_bound
#print axioms audit_bound
#print axioms meld_bound
#print axioms linear_melds
#print axioms event_bound
#print axioms skip_bound
#print axioms block_bound
end Ticket.Machine.Leftist.Cost

