import Timed

/-! Count structural work. Waking a bank releases its main file and
possibly several outer files. An adoption takes over a sleeping bank. A
prefix file is absorbed by pack. None of these counts charges file size. -/
namespace Ticket.Machine.Jump
open Scale

def released (t : Nat) (b : Bank) : Nat :=
  if b.root.due ≤ t then 1+b.rest.length
  else if mature t b.rest = [] then 0
  else 1+(mature t b.rest).length

def awaken (t : Nat) (b : Bank) : Nat := if released t b = 0 then 0 else 1

def sources (t : Nat) (bs : List Bank) := total (awaken t) bs + total (released t) bs

theorem wake_balance (t : Nat) (b : Bank) :
    saved (Harvest.wake t b) + awaken t b + released t b = b.rest.length+2 := by
  by_cases due : b.root.due ≤ t
  · simp [Harvest.wake,due,saved,awaken,released,rank_nil]
    omega
  · by_cases sl : mature t b.rest = []
    · simp [Harvest.wake,due,sl,saved,awaken,released,rank_nil,rank_cons]
    · have parts := (maturity_perm t b.rest).length_eq
      rw [List.length_append] at parts
      simp [Harvest.wake,due,sl,saved,awaken,released,rank_nil]
      omega

theorem harvest_balance (t : Nat) (fresh : IDs) (bs : List Bank) :
    saved (takeAll t fresh bs) + sources t bs = rank bs := by
  unfold sources
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [takeAll,saved_plus,total_cons,total_cons,rank_cons]
    have := wake_balance t b
    omega

def adoptions (root : Chunk) (bs : List Bank) :=
  if root.mass = 0 then 0 else (takeIn root.due bs).length

def packed (root : Chunk) (fs : List Chunk) (bs : List Bank) :=
  if root.mass = 0 then 0 else
    (pack (ranked (fs ++ files (takeIn root.due bs))) root.mass).1.length

theorem assemble_balance (r : Chunk) (fs : List Chunk) (bs : List Bank) :
    rank (assemble r fs bs) + adoptions r bs + packed r fs bs ≤
      fs.length + rank bs + 2 := by
  by_cases zero : r.mass = 0
  · rw [packed,if_pos zero,Nat.add_zero]
    exact assemble_rank r fs bs
  · let queue := ranked (fs ++ files (takeIn r.due bs))
    have adopt := (adopt_perm r.due bs).length_eq
    rw [List.length_append] at adopt
    have banks : (takeIn r.due bs).length + (leave r.due bs).length = bs.length := by
      rw [← List.length_append]
      exact (List.filter_append_perm (early r.due) bs).length_eq
    have len : queue.length = fs.length + (files (takeIn r.due bs)).length := by
      rw [← List.length_append]
      exact (ranked_perm _).length_eq
    have packing := congrArg List.length (packed_parts queue r.mass)
    rw [List.length_append] at packing
    simp only [assemble,adoptions,packed,if_neg zero,rank_cons]
    change (pack queue r.mass).2.length + 2 + rank (leave r.due bs)
      + (takeIn r.due bs).length + (pack queue r.mass).1.length ≤ _
    unfold rank
    omega

def transfers (t : Nat) (p : Nat → Nat) (fresh : IDs) (bs : List Bank) :=
  let a := takeAll t fresh bs
  let r := a.root p t
  adoptions r a.idle + packed r a.pool a.idle

/-- Counts bank wake-ups, released files, adopted sleeping banks and
absorbed prefix files. -/
def touches (t : Nat) (p : Nat → Nat) (fresh : IDs) (bs : List Bank) :=
  sources t bs + transfers t p fresh bs

/-- For a tick without a batch the first woken bank and main file
are allowed as a renewal. All additional work is structural. -/
def changes (t : Nat) (p : Nat → Nat) (fresh : IDs) (bs : List Bank) :=
  (sources t bs - (if fresh = [] then 2 else 0)) + transfers t p fresh bs

theorem touches_bound (t : Nat) (p : Nat → Nat) (fresh : IDs) (bs : List Bank) :
    touches t p fresh bs + rank (execute t p fresh bs) ≤ rank bs + 2 := by
  let a := takeAll t fresh bs
  have given : saved a + sources t bs = rank bs := harvest_balance t fresh bs
  have done := assemble_balance (a.root p t) a.pool a.idle
  change sources t bs + (adoptions (a.root p t) a.idle + packed (a.root p t) a.pool a.idle)
    + rank (assemble (a.root p t) a.pool a.idle) ≤ _
  unfold saved at given
  omega

theorem changes_bound (t : Nat) (p : Nat → Nat) (fresh : IDs) (bs : List Bank) :
    changes t p fresh bs + rank (execute t p fresh bs) ≤ rank bs + 2*ticket fresh := by
  by_cases none : fresh = []
  · subst fresh
    have rate : ticket ([] : IDs) = 0 := rfl
    rw [changes,if_pos rfl,rate,Nat.mul_zero,Nat.add_zero]
    by_cases sl : Quiet (t+1) bs
    · have cap := initial_bound p t [] bs
      rw [rate,Nat.mul_zero,Nat.add_zero] at cap
      have savedEq : saved (takeAll t [] bs) = rank bs := by
        rw [quiet_take sl (Nat.lt_succ_self t),saved]
        simp
      have balance := harvest_balance t [] bs
      have idle : transfers t p [] bs = 0 := by
        rw [transfers,quiet_take sl (Nat.lt_succ_self t)]
        rfl
      omega
    · have busy := (harvest_class t bs sl).1
      have balance := harvest_balance t [] bs
      have charged := touches_bound t p [] bs
      rw [touches] at charged
      omega
  · rw [changes,if_neg none,Nat.sub_zero,ticket,if_neg none,Nat.mul_one]
    exact touches_bound _ _ _ _

theorem blank_rank (p : Nat → Nat) (t : Nat) (bs : List Bank) (n : Nat) :
    rank (blankRun p t bs n) ≤ rank bs := by
  induction n generalizing t bs with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have first := initial_bound p t [] bs
    have rate : ticket ([] : IDs) = 0 := rfl
    rw [rate,Nat.mul_zero,Nat.add_zero] at first
    exact Nat.le_trans (ih (t+1) (execute t p [] bs)) first

theorem move_rank {p : Nat → Nat} {t n : Nat} {bs : List Bank} (m : Move p t bs n) :
    rank m.after ≤ rank (execute t p [] bs) := by
  rw [← m.exactState]
  have more := m.progress
  cases h : m.ticks with
  | zero => omega
  | succ k => exact blank_rank p (t+1) (execute t p [] bs) k


structure Volume where
  woken : Nat
  removed : Nat
  adopted : Nat
  absorbed : Nat
  extra : Nat
deriving Repr, DecidableEq

def Volume.actions (v : Volume) := v.woken + v.removed + (v.adopted + v.absorbed)

def Volume.plus (a b : Volume) : Volume :=
  ⟨a.woken+b.woken,a.removed+b.removed,a.adopted+b.adopted,a.absorbed+b.absorbed,
    a.extra+b.extra⟩

def Volume.zero : Volume := ⟨0,0,0,0,0⟩

theorem plus_actions (a b : Volume) : (a.plus b).actions = a.actions + b.actions := by
  simp only [Volume.actions,Volume.plus]
  omega

def observe (t : Nat) (p : Nat → Nat) (fresh : IDs) (bs : List Bank) : Volume :=
  let a := takeAll t fresh bs
  let r := a.root p t
  ⟨total (awaken t) bs,total (released t) bs,adoptions r a.idle,packed r a.pool a.idle,
    changes t p fresh bs⟩

def survey (p : Nat → Nat) (t : Nat) (bs : List Bank) (n : Nat) : Volume :=
  if more : 0 < n then
    let m := choose p t n more bs
    (observe t p [] bs).plus (survey p (t+m.ticks) m.after (n-m.ticks))
  else Volume.zero
termination_by n
decreasing_by exact shrink _

structure Budget (a : Volume) (old new rounds fresh : Nat) : Prop where
  actions : a.actions + new ≤ old + 2*rounds
  structural : a.extra + new ≤ old + 2*fresh
  part : a.adopted + a.absorbed ≤ a.extra

theorem Budget.chain {a b : Volume} {old mid new r s m n : Nat}
    (left : Budget a old mid r m) (right : Budget b mid new s n) :
    Budget (a.plus b) old new (r+s) (m+n) := by
  obtain ⟨a1,a2,a3⟩ := left
  obtain ⟨b1,b2,b3⟩ := right
  constructor
  · rw [plus_actions]
    omega
  · simp only [Volume.plus]; omega
  · simp only [Volume.plus]; omega

theorem Budget.observe {p : Nat → Nat} {t : Nat} {bs : List Bank} {fresh : IDs}
    {after : List Bank} (next : rank after ≤ rank (execute t p fresh bs)) :
    Budget (Jump.observe t p fresh bs) (rank bs) (rank after) 1 (ticket fresh) := by
  constructor
  · change touches t p fresh bs + rank after ≤ _
    have := touches_bound t p fresh bs
    omega
  · change changes t p fresh bs + rank after ≤ _
    have := changes_bound t p fresh bs
    omega
  · change transfers t p fresh bs ≤ changes t p fresh bs
    rw [changes]
    omega

theorem Budget.empty (r : Nat) : Budget Volume.zero r r 0 0 := by
  constructor <;> simp [Volume.actions,Volume.zero]

theorem survey_bound (p : Nat → Nat) (t : Nat) (bs : List Bank) (n : Nat) :
    Budget (survey p t bs n) (rank bs) (rank (fast p t bs n)) (jumps p t bs n) 0 := by
  induction n using Nat.strongRecOn generalizing t bs with
  | ind n ih =>
    rw [survey,fast,jumps]
    by_cases more : 0 < n
    · rw [dif_pos more,dif_pos more,dif_pos more]
      let m := choose p t n more bs
      have left := Budget.observe (move_rank m)
      exact left.chain (ih (n-m.ticks) (shrink m) (t+m.ticks) m.after)
    · rw [dif_neg more,dif_neg more,dif_neg more]
      exact Budget.empty _

def surveySegment (p : Nat → Nat) (t : Nat) (fresh : IDs) (bs : List Bank) : Nat → Volume
  | 0 => Volume.zero
  | n+1 => (observe t p fresh bs).plus (survey p (t+1) (execute t p fresh bs) n)

theorem surveySegment_bound (p : Nat → Nat) (t : Nat) (fresh : IDs)
    (bs : List Bank) (n : Nat) :
    let r := timedSegment p t fresh bs n
    Budget (surveySegment p t fresh bs n) (rank bs) (rank r.1) r.2 (ticket fresh) := by
  cases n with
  | zero => constructor <;> simp [surveySegment,timedSegment,Volume.actions,Volume.zero]
  | succ n =>
    simp only [timedSegment,measured_eq,surveySegment]
    have first := Budget.observe (p:=p) (bs:=bs) (t:=t) (fresh:=fresh) (Nat.le_refl _)
    exact first.chain (survey_bound p _ _ n)

end Ticket.Machine.Jump

namespace Ticket.Machine.Raw.Fractional
open Scale Jump

def auditUpdate (c : Live) (i : Nat) (fresh : IDs) (fees : Nat → Fee) :=
  let ids := c.seen ++ fresh
  let d := Nat.lcm c.grid (common (ids.map fees))
  let bs := c.pools.map (bank (d/c.grid))
  surveySegment (fun x => (fees x).units d) (i*d) fresh bs d

theorem auditUpdate_bound (c : Live) (i : Nat) (fresh : IDs) (fees : Nat → Fee) :
    let r := timedUpdate c i fresh fees
    Budget (auditUpdate c i fresh fees) (rank c.pools) (rank r.1.pools) r.2 (ticket fresh) := by
  let d := Nat.lcm c.grid (common ((c.seen ++ fresh).map fees))
  let p := fun x => (fees x).units d
  have h := surveySegment_bound p (i*d) fresh (c.pools.map (bank (d/c.grid))) d
  simp only [rank_map] at h
  exact h

def audit (p : Tape) (i : Nat) (c : Live) : List IDs → Volume
  | [] => Volume.zero
  | fresh::xs =>
    let h := timedUpdate c i fresh (p i)
    (auditUpdate c i fresh (p i)).plus (audit p (i+1) h.1 xs)

theorem audit_bound (p : Tape) (i : Nat) (c : Live) (xs : List IDs) :
    let r := measure p i c xs
    Budget (audit p i c xs) (rank c.pools) (rank r.final.pools) r.rounds (total ticket xs) := by
  induction xs generalizing i c with
  | nil => exact Budget.empty _
  | cons f xs ih =>
    exact (auditUpdate_bound c i f (p i)).chain (ih (i+1) (timedUpdate c i f (p i)).1)

def volume (xs : List IDs) (p : Tape) := audit p 0 empty xs

theorem volume_bound (xs : List IDs) (p : Tape) :
    let v := volume xs p
    let r := timed xs p
    v.actions + rank r.final.pools ≤ 2*r.rounds ∧
    v.extra + rank r.final.pools ≤ 2*total ticket xs ∧
    v.adopted + v.absorbed ≤ v.extra := by
  have h : Budget (volume xs p) 0 (rank (timed xs p).final.pools)
      (timed xs p).rounds (total ticket xs) := audit_bound p 0 empty xs
  exact ⟨by simpa using h.actions,by simpa using h.structural,h.part⟩

theorem linear_actions (xs : List IDs) (p : Tape) :
    let v := volume xs p
    v.actions ≤ 44*xs.length ∧ v.adopted + v.absorbed ≤ 2*total ticket xs := by
  obtain ⟨actions,structural,part⟩ := volume_bound xs p
  have := (linear_rounds xs p).1
  dsimp only
  constructor <;> omega

#print axioms harvest_balance
#print axioms changes_bound
#print axioms survey_bound
#print axioms volume_bound
#print axioms linear_actions
end Ticket.Machine.Raw.Fractional

