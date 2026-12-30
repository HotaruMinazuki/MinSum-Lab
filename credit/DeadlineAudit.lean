import Std

/-!
Deadline-only pools, with scaled rational costs. The trigger inequalities,
retained ownership, and fee bounds below use only integer linear arithmetic.
An unbounded common scale is available for each finite rational instance.
The proof for arbitrary real data is in the accompanying audit.
-/
namespace DeadlineAudit

structure Params where
  H : Nat
  L : Nat
  Z : Nat
  hpos : 0 < H
  lpos : 0 < L
  zpos : 0 < Z

/-- h=H/Z and l=L/Z. Physical times in this section have Z times as many
ticks as weights. slot orders events even when their time fields agree. -/
structure Atom where
  slot : Nat
  lo : Nat
  issued : Nat
  prior : Nat  -- nominal mass of old released pieces, excluding new records
  weight : Nat
  pos : 0 < weight

def waitFor (p : Params) (a : Atom) := p.H * a.prior
def lengthOf (p : Params) (a : Atom) := p.L * a.weight
def duration (p : Params) (a : Atom) := waitFor p a + lengthOf p a
def finish (p : Params) (a : Atom) := a.issued + duration p a
def start (p : Params) (a : Atom) := a.issued + waitFor p a
def paying (p : Params) (a : Atom) (t : Nat) := start p a ≤ t ∧ t < finish p a
def contains (a : Atom) (cut : Nat) := a.lo ≤ cut ∧ cut ≤ a.slot

variable {p : Params}

theorem starts_before_end (a : Atom) : start p a < finish p a := by
  have h : 0 < lengthOf p a := Nat.mul_pos p.lpos a.pos
  unfold start finish duration
  omega

/-- Cases for one particular old record. It resides in the newly issued
owner's pool or in a strictly later-ending old pool. A whole-pool takeover
moves it to the same or a later deadline without releasing that record.
A zero-output re-packing preserves the owner and requires no move. -/
inductive Holds (p : Params) (a : Atom) : Atom → Prop
  | taken : Holds p a a
  | stays (u : Atom) (longer : finish p a < finish p u) : Holds p a u
  | transfer {u v : Atom} (hist : Holds p a u) (up : finish p u ≤ finish p v) :
      Holds p a v

theorem deadline_chain {a u : Atom} (h : Holds p a u) :
    finish p a ≤ finish p u := by
  induction h with
  | taken => exact Nat.le_refl _
  | stays _ later => exact Nat.le_of_lt later
  | transfer _ up ih => exact Nat.le_trans ih up

/-- A true release requires a timeout or enough ready nominal mass.
The second clause already includes the ready mass in b.prior. -/
def Trigger (p : Params) (u b : Atom) : Prop :=
  finish p u ≤ b.issued ∨ duration p u ≤ waitFor p b

theorem overload_sufficient {u b : Atom} {ready : Nat}
    (threshold : duration p u ≤ p.H * ready) (selected : ready ≤ b.prior) :
    Trigger p u b := by
  exact Or.inr (Nat.le_trans threshold (Nat.mul_le_mul_left p.H selected))

theorem trigger_gap {u b : Atom} (timeOrder : u.issued ≤ b.issued)
    (release : Trigger p u b) : finish p u ≤ start p b := by
  unfold Trigger finish at release
  unfold finish start
  omega

theorem absorb_trigger {u b : Atom} (timeOrder : u.issued ≤ b.issued)
    (release : Trigger p u b) : finish p u ≤ finish p b := by
  have a := trigger_gap timeOrder release
  have c := starts_before_end (p:=p) b
  omega

theorem first_issue {a u b : Atom} (hist : Holds p a u)
    (timeOrder : u.issued ≤ b.issued) (release : Trigger p u b) :
    finish p a ≤ start p b := by
  exact Nat.le_trans (deadline_chain hist) (trigger_gap timeOrder release)

inductive Recycled (p : Params) (a : Atom) : Atom → Prop
  | first {u b : Atom} (hist : Holds p a u) (timeOrder : u.issued ≤ b.issued)
      (release : Trigger p u b) : Recycled p a b
  | next {b c : Atom} (hist : Recycled p a b) (done : finish p b ≤ c.issued) :
      Recycled p a c

theorem all_issues {a b : Atom} (h : Recycled p a b) :
    finish p a ≤ start p b := by
  induction h with
  | first hist later rel => exact first_issue hist later rel
  | @next b c _ done ih =>
    have less := starts_before_end (p:=p) b
    unfold start at *
    omega

theorem disjoint {a b : Atom} {tick : Nat}
    (old : paying p a tick) (newer : paying p b tick)
    (route : b.lo ≤ a.slot → Recycled p a b) : a.slot < b.lo := by
  by_cases oldRecord : b.lo ≤ a.slot
  · have gap := all_issues (route oldRecord)
    unfold paying at *
    omega
  · omega

theorem one_late_at_cut {a b : Atom} {tick cut : Nat}
    (old : paying p a tick) (newer : paying p b tick)
    (route : b.lo ≤ a.slot → Recycled p a b)
    (x : contains a cut) (y : contains b cut) : False := by
  have h := disjoint old newer route
  unfold contains at *
  omega

theorem one_early_per_record {a b : Atom} {t cut : Nat}
    (mature : finish p a ≤ b.issued) (ordered : b.issued ≤ cut) (after : cut ≤ t) :
    ¬ paying p a t := by
  unfold paying
  omega

/-- For a zero-output release a nonempty remnant keeps the previous owner.
The remnant's fresh prefix is strictly below its own threshold. -/
theorem zero_refresh {u : Atom} {ready written : Nat}
    (excess : duration p u ≤ p.H * ready)
    (pack : p.H * written < duration p u) :
    written ≤ ready := by
  have bound : p.H * written ≤ p.H * ready := by omega
  exact Nat.le_of_mul_le_mul_left bound p.hpos

/-- The next visit is the first new activation involving this record, or a
fictitious weight 0 at the terminal horizon. 'booked' is paid service divided
by c. The constraints follow from pointwise monotonicity over the full
service window. A terminal incomplete atom needs only the lower bound 0. -/
structure Visit where
  birth : Nat
  following : Nat
  booked : Nat
  late_floor : following ≤ booked
  never_overpaid : booked ≤ birth

inductive Path : Nat → List Visit → Prop
  | nil {initial : Nat} : Path initial []
  | cons {v : Visit} {vs : List Visit} (next : Path v.following vs) :
      Path v.birth (v :: vs)

def total (f : Visit → Nat) (xs : List Visit) := (xs.map f).sum

theorem ledger {initial : Nat} {history : List Visit}
    (chain : Path initial history) :
    total Visit.birth history ≤ total Visit.booked history + initial := by
  induction chain with
  | nil => simp [total]
  | @cons v vs _ ih =>
    have h := v.late_floor
    have u := v.never_overpaid
    unfold total at *
    simp only [List.map_cons, List.sum_cons]
    omega

/-- The representative is a new record or one that was positive when
its most recent raw atom was issued. It therefore did not pass through
a zero archive on the way to this release. -/
structure Archive where
  birth : Nat
  slot : Nat
  issued : Nat
  prior : Nat

def archiveStart (p : Params) (z : Archive) := z.issued + p.H * z.prior

inductive ReachesArchive (p : Params) (a : Atom) (z : Archive) : Prop
  | direct {u : Atom} (old : Holds p a u) (ordered : u.issued ≤ z.issued)
      (release : finish p u ≤ z.issued ∨ duration p u ≤ p.H * z.prior) :
      ReachesArchive p a z
  | reissued {b : Atom} (issued : Recycled p a b) (done : finish p b ≤ z.issued) :
      ReachesArchive p a z

theorem archive_gap {a : Atom} {z : Archive} (route : ReachesArchive p a z) :
    finish p a ≤ archiveStart p z := by
  cases route with
  | @direct u old ordered release =>
    have gap := deadline_chain old
    unfold archiveStart
    unfold finish at *
    omega
  | @reissued b issued done =>
    have h := all_issues issued
    have hh := starts_before_end (p:=p) b
    unfold archiveStart
    omega

/-- A positive activation absorbs the archive immediately. While the
archive is paying, every live positive plan is therefore earlier than z.
The archive interval is [representative birth, current payment event].
It is evaluated at each tick and is always in the late class. -/
theorem archive_disjoint {a : Atom} {z : Archive} {tick : Nat}
    (active : paying p a tick) (pastWait : archiveStart p z ≤ tick)
    (absorbed : a.slot < z.slot)
    (trace : a.slot < z.slot → z.birth ≤ a.slot → ReachesArchive p a z) :
    a.slot < z.birth := by
  by_cases h : z.birth ≤ a.slot
  · have gap := archive_gap (trace absorbed h)
    unfold paying at *
    omega
  · omega

theorem archive_one_at_cut {a : Atom} {z : Archive} {tick cut : Nat}
    (active : paying p a tick) (pastWait : archiveStart p z ≤ tick)
    (absorbed : a.slot < z.slot)
    (trace : a.slot < z.slot → z.birth ≤ a.slot → ReachesArchive p a z)
    (positiveHit : contains a cut) (zeroHit : z.birth ≤ cut) : False := by
  have g := archive_disjoint active pastWait absorbed trace
  unfold contains at *
  omega

/-- A zero release may need to re-pack several triggered remainders.
Their aggregate charged mass is bounded by disjoint selected input mass.
One initial unpaid read window then fits in the same activation budget. -/
theorem archive_wait_budget {mass pack waitTicks : Nat}
    (refresh : pack ≤ mass) (waitLimit : waitTicks ≤ p.H * mass) :
    p.Z * pack + waitTicks ≤ p.Z * mass + 2 * (p.H * mass) := by
  have h := Nat.mul_le_mul_left p.Z refresh
  omega

def rational : Params := ⟨7,10,10,by decide,by decide,by decide⟩

/-- Cost units are 1/35. A prefix costs at most D/h; two reader slots
cost at most 2D in total. h=7/10 and l=1. This affine bound is valid also
when the old nominal input is zero or less than the new mass. -/
theorem positive_fee (a : Atom) {pack fee : Nat}
    (small : rational.H * pack ≤ duration rational a)
    (upper : fee ≤ 35 * (a.weight + pack) + 7 * duration rational a) :
    fee + 84 * a.weight ≤ 239 * a.weight + 84 * a.prior := by
  simp only [duration, waitFor, lengthOf, rational] at *
  omega

theorem zero_fee {mass pack waiting : Nat}
    (small : pack ≤ mass) (limit : 10 * waiting ≤ 7 * mass) :
    35 * (pack + waiting) + 84 * 0 ≤ 239 * 0 + 84 * mass := by
  omega

/-- Each event consumes some old nominal mass and may issue one atom,
possibly of mass zero. Prefix merging and whole-pool moves never duplicate
live nominal mass. 'fee' is already scaled by 35. -/
inductive Flow : Nat → Nat → Nat → Nat → Prop
  | empty : Flow 0 0 0 0
  | step {consumed minted live costs m w fee : Nat}
      (past : Flow consumed minted live costs) (enough : m ≤ live)
      (localFee : fee + 84 * w ≤ 239 * w + 84 * m) :
      Flow (consumed + m) (minted + w) (live - m + w) (costs + fee)

theorem conserved {consumed minted live costs : Nat}
    (run : Flow consumed minted live costs) :
    consumed + live = minted ∧ costs + 84 * live ≤ 239 * minted := by
  induction run with
  | empty => omega
  | step _ _ _ ih => omega

/-- Cost units are 1/35. Archive payments belong to the second class.
No separate additive read term survives this calculation. -/
theorem uniform_bound {initial build reads before after consumed minted live costs
    archive alg : Nat}
    (run : Flow consumed minted live costs)
    (births : initial ≤ build)
    (old : before ≤ 239 * (build - initial))
    (late : after ≤ 239 * reads)
    (ledgerEnd : 239 * minted + archive ≤ before + after + 239 * initial)
    (physical : 35 * alg ≤ costs + archive) :
    35 * alg + 84 * live ≤ 239 * (build + reads) := by
  have bound := conserved run
  omega

#print axioms DeadlineAudit.deadline_chain
#print axioms DeadlineAudit.overload_sufficient
#print axioms DeadlineAudit.trigger_gap
#print axioms DeadlineAudit.absorb_trigger
#print axioms DeadlineAudit.first_issue
#print axioms DeadlineAudit.all_issues
#print axioms DeadlineAudit.one_late_at_cut
#print axioms DeadlineAudit.one_early_per_record
#print axioms DeadlineAudit.zero_refresh
#print axioms DeadlineAudit.ledger
#print axioms DeadlineAudit.archive_gap
#print axioms DeadlineAudit.archive_disjoint
#print axioms DeadlineAudit.archive_one_at_cut
#print axioms DeadlineAudit.archive_wait_budget
#print axioms DeadlineAudit.positive_fee
#print axioms DeadlineAudit.zero_fee
#print axioms DeadlineAudit.conserved
#print axioms DeadlineAudit.uniform_bound
end DeadlineAudit
namespace DeadlineAudit.Five

def unit : Params := ⟨1,1,1,by decide,by decide,by decide⟩

/-- At the first external deadline the full logical prefix is mature.
Maximality plus the first outsider supplies the old-mass trigger. -/
theorem prefix_release {u b : Atom} {headDue headMass extDue extMass : Nat}
    (order : headDue ≤ extDue) (now : extDue ≤ b.issued)
    (crossing : duration unit u ≤ headMass + extMass)
    (selected : headMass + extMass ≤ b.prior) :
    headDue ≤ b.issued ∧ Trigger unit u b := by
  refine ⟨Nat.le_trans order now, Or.inr ?_⟩
  simp only [waitFor, unit, Nat.one_mul]
  exact Nat.le_trans crossing selected

/-- Whole-file adoption and owner/prefix separation can leave an old
physical file unchanged. Its old responsibility was core plus transferred.
The new output covers the transferred portion and the added payload. -/
theorem assignment_transfer {X : Type} {core transferred added old new : X → Prop}
    (oldFile : ∀ x, core x ∨ transferred x → old x)
    (newFile : ∀ x, transferred x ∨ added x → new x)
    (unique : ∀ x, core x → ¬ (transferred x ∨ added x)) :
    (∀ x, core x → old x) ∧
    (∀ x, core x ∨ transferred x ∨ added x → old x ∨ new x) ∧
    (∀ x, ¬ (core x ∧ (transferred x ∨ added x))) := by
  refine ⟨fun x hx => oldFile x (Or.inl hx), ?_, ?_⟩
  · intro x hx
    rcases hx with kept | moved
    · exact Or.inl (oldFile x (Or.inl kept))
    · exact Or.inr (newFile x moved)
  · intro x h
    exact unique x h.1 h.2

/-- Non-arrival events remove at least one physical file, even when
every triggering pool's owner survives. Each such owner has at least
one different matured external file, so the surviving owner count plus
one never exceeds the old main count plus the retired external count. -/
theorem file_count {main survivors retired kept output : Nat}
    (triggered : 0 < main)
    (_left : survivors ≤ main)
    (oneEach : survivors ≤ retired)
    (newFiles : output ≤ kept + survivors + 1) :
    output ≤ kept + main + retired := by
  omega

/-- Each whole physical file has a nonempty assigned list of raw atoms;
its deadline is realized by an assigned atom. Stable files admit one
unripe witness each. This sum counts each raw occurrence separately. -/
def unripe (t : Nat) (xs : List Atom) : Nat :=
  (xs.filter fun x => decide (t < finish unit x)).length

theorem stable_files {t : Nat} {files : List (List Atom)}
    (witness : ∀ block ∈ files, ∃ a ∈ block, t < finish unit a) :
    files.length ≤ (files.map (unripe t)).sum := by
  induction files with
  | nil => simp
  | cons block files ih =>
    obtain ⟨h, rest⟩ := List.forall_mem_cons.mp witness
    obtain ⟨a, mem, later⟩ := h
    have inList : a ∈ block.filter (fun x => decide (t < finish unit x)) :=
      List.mem_filter.mpr ⟨mem, decide_eq_true later⟩
    have pos : 0 < unripe t block := List.length_pos_of_mem inList
    have h := ih rest
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

theorem main_fee (a : Atom) {pack fee : Nat}
    (short : pack < duration unit a)
    (cost : fee ≤ a.weight + pack + duration unit a) :
    fee + 2*a.weight ≤ 5*a.weight + 2*a.prior := by
  simp only [duration, waitFor, lengthOf, unit, Nat.one_mul] at *
  omega

theorem remnant_fee (a : Atom) {pack fee released : Nat}
    (short : pack < duration unit a)
    (trigger : duration unit a ≤ released)
    (cost : fee ≤ a.weight + pack) :
    fee ≤ 2*released := by
  simp only [duration, waitFor, lengthOf, unit, Nat.one_mul] at *
  omega

theorem no_remnant_fee {waiting released : Nat}
    (limit : waiting ≤ released) : waiting ≤ 2*released := by omega

inductive Flow : Nat → Nat → Nat → Nat → Prop
  | empty : Flow 0 0 0 0
  | step {consumed minted live costs m w fee : Nat}
      (past : Flow consumed minted live costs) (enough : m ≤ live)
      (localFee : fee + 2*w ≤ 5*w + 2*m) :
      Flow (consumed + m) (minted + w) (live - m + w) (costs + fee)

theorem conserved {consumed minted live costs : Nat}
    (run : Flow consumed minted live costs) :
    consumed + live = minted ∧ costs + 2*live ≤ 5*minted := by
  induction run with
  | empty => omega
  | step _ _ _ ih => omega

theorem competitive {initial build reads before after consumed minted live costs
    archive alg : Nat}
    (run : Flow consumed minted live costs)
    (births : initial ≤ build)
    (old : before ≤ 5 * (build - initial))
    (late : after ≤ 5 * reads)
    (ledgerEnd : 5 * minted + archive ≤ before + after + 5 * initial)
    (physical : alg ≤ costs + archive) :
    alg + 2*live ≤ 5 * (build + reads) := by
  have bound := conserved run
  omega

#print axioms DeadlineAudit.Five.prefix_release
#print axioms DeadlineAudit.Five.assignment_transfer
#print axioms DeadlineAudit.Five.file_count
#print axioms DeadlineAudit.Five.stable_files
#print axioms DeadlineAudit.Five.main_fee
#print axioms DeadlineAudit.Five.remnant_fee
#print axioms DeadlineAudit.Five.no_remnant_fee
#print axioms DeadlineAudit.Five.conserved
#print axioms DeadlineAudit.Five.competitive
end DeadlineAudit.Five

