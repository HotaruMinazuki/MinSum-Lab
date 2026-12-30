import Std

/-!
Core audit of whole-file deadline pools. For each finite rational trajectory
use common ticks. A base contains positive raw service windows. A window is
never created for a zero-output event. It is possible that every raw weight
has already dropped to zero during its scheduled service. The schedule of
slots then remains unchanged, independently of the money actually collected.
-/
namespace WholeAudit

structure Slot where
  start : Nat
  amount : Nat

def pays (a : Slot) (t : Nat) : Prop := a.start ≤ t ∧ t < a.start + a.amount

structure Base where
  due : Nat
  mass : Nat
  raw : List Slot

def supported (s : Nat) (b : Base) : Prop :=
  ∀ t, s ≤ t → t < b.due → ∃ a ∈ b.raw, pays a t

def valid (s : Nat) (b : Base) : Prop :=
  s < b.due ∧ b.due ≤ s + b.mass ∧ supported s b

def inherited : List Base → Nat
  | [] => 0
  | b :: bs => b.mass + inherited bs

def members : List Base → List Slot
  | [] => []
  | b :: bs => b.raw ++ members bs

def lastDue (s : Nat) : List Base → Nat
  | [] => s
  | b :: bs => max b.due (lastDue s bs)

def assemble (s w : Nat) (bs : List Base) : Base :=
  ⟨lastDue s bs + w, inherited bs + w,
   (if w = 0 then [] else [⟨lastDue s bs,w⟩]) ++ members bs⟩

theorem no_zero_slot (s : Nat) (bs : List Base) :
    (assemble s 0 bs).raw = members bs := by simp [assemble]

theorem due_lower (s : Nat) (bs : List Base) : s ≤ lastDue s bs := by
  induction bs with
  | nil => simp [lastDue]
  | cons b bs ih => simp only [lastDue]; omega

theorem due_member {s : Nat} {b : Base} {bs : List Base} (h : b ∈ bs) :
    b.due ≤ lastDue s bs := by
  induction bs with
  | nil => simp at h
  | cons u us ih =>
    simp only [lastDue]
    rcases List.mem_cons.mp h with rfl | tail
    · omega
    · have q := ih tail
      omega

theorem due_upper {s : Nat} {bs : List Base}
    (ok : ∀ b ∈ bs, valid s b) : lastDue s bs ≤ s + inherited bs := by
  induction bs with
  | nil => simp [lastDue, inherited]
  | cons u us ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ok
    have h := head.2.1
    have q := ih tail
    simp only [lastDue, inherited]
    omega

/-- Up to the latest inherited deadline, an inherited slot always exists. -/
theorem inherited_support {s t : Nat} {bs : List Base}
    (ok : ∀ b ∈ bs, valid s b) (now : s ≤ t) (later : t < lastDue s bs) :
    ∃ a ∈ members bs, pays a t := by
  induction bs with
  | nil => simp [lastDue] at later; omega
  | cons u us ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ok
    simp only [lastDue] at later
    by_cases current : t < u.due
    · obtain ⟨a,mem,pay⟩ := head.2.2 t now current
      exact ⟨a,List.mem_append.mpr (Or.inl mem),pay⟩
    · obtain ⟨a,mem,pay⟩ := ih tail (by omega)
      exact ⟨a,List.mem_append.mpr (Or.inr mem),pay⟩

/-- This proves the entire new base has no uncovered time before expiry,
including a zero-weight activation with at least one surviving base. -/
theorem base_support {s w : Nat} {bs : List Base}
    (ok : ∀ b ∈ bs, valid s b) : supported s (assemble s w bs) := by
  intro t now later
  simp only [assemble] at later ⊢
  by_cases h : t < lastDue s bs
  · obtain ⟨a,mem,pay⟩ := inherited_support ok now h
    exact ⟨a,List.mem_append.mpr (Or.inr mem),pay⟩
  · have ne : w ≠ 0 := by omega
    refine ⟨⟨lastDue s bs,w⟩, ?_, ?_⟩
    · simp [ne]
    · unfold pays
      simp only
      omega

theorem assembled_valid {s w : Nat} {bs : List Base}
    (ok : ∀ b ∈ bs, valid s b) (live : 0 < inherited bs + w) :
    valid s (assemble s w bs) := by
  refine ⟨?_, ?_, base_support ok⟩
  · have h := due_lower s bs
    simp only [assemble]
    by_cases pos : 0 < w
    · omega
    · cases bs with
      | nil => simp [inherited] at live; omega
      | cons u us =>
        have future := (List.forall_mem_cons.mp ok).1.1
        simp only [lastDue]
        omega
  · have b := due_upper ok
    simp only [assemble]
    omega

/-- Whole takeovers retain a current base's schedule for the remaining
interval even if its physical contents acquire a new deadline elsewhere. -/
theorem support_later {s r : Nat} {b : Base} (good : valid s b)
    (clock : s ≤ r) (alive : r < b.due) : valid r b := by
  have h := good.2.1
  exact ⟨alive, by omega, fun t u => good.2.2 t (Nat.le_trans clock u)⟩

def filesPay (t : Nat) (bs : List Base) :=
  ((members bs).filter fun a => decide (a.start ≤ t ∧ t < a.start + a.amount)).length

/-- One active paying window per stable physical file. The occurrence
sum counts assigned slots; the partition invariant makes these disjoint. -/
theorem file_slots {s : Nat} {bs : List Base} (ok : ∀ b ∈ bs, valid s b) :
    bs.length ≤ filesPay s bs := by
  induction bs with
  | nil => simp [filesPay, members]
  | cons u us ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ok
    obtain ⟨a,mem,pay⟩ := head.2.2 s (Nat.le_refl _) head.1
    have inList : a ∈ u.raw.filter
        (fun z => decide (z.start ≤ s ∧ s < z.start + z.amount)) :=
      List.mem_filter.mpr ⟨mem,decide_eq_true pay⟩
    have pos := List.length_pos_of_mem inList
    have rem := ih tail
    simp only [filesPay, members, List.filter_append, List.length_append,
      List.length_cons] at rem ⊢
    omega

/-- Every early release pays for its own inherited base through the
maximal prefix and the first external piece. -/
theorem prefix_funds_base {u : Base} {headDue headMass extDue extMass ready s : Nat}
    (order : headDue ≤ extDue) (trigger : extDue ≤ s)
    (maximal : u.mass ≤ headMass + extMass)
    (consumed : headMass + extMass ≤ ready) :
    headDue ≤ s ∧ u.mass ≤ ready := by omega

/-- Natural expirations add input but never an inherited base. Early
releases add both. The whole-file split is logical only. -/
inductive Capture : List Base → Nat → Prop
  | empty : Capture [] 0
  | expired {bs : List Base} {m q : Nat} (prev : Capture bs m) :
      Capture bs (m+q)
  | early {bs : List Base} {b : Base} {m q : Nat}
      (prev : Capture bs m) (paid : b.mass ≤ q) :
      Capture (b::bs) (m+q)

theorem carried_le_old {bs : List Base} {m : Nat} (h : Capture bs m) :
    inherited bs ≤ m := by
  induction h with
  | empty => simp [inherited]
  | expired _ ih => omega
  | early _ _ ih => simp only [inherited]; omega

theorem base_empty {s w : Nat} {bs : List Base}
    (ok : ∀ b ∈ bs, valid s b) (zero : inherited bs + w = 0) :
    bs = [] ∧ w = 0 := by
  cases bs with
  | nil => simp [inherited] at *; assumption
  | cons b bs =>
    obtain ⟨future,limit,_⟩ := (List.forall_mem_cons.mp ok).1
    simp only [inherited] at zero
    omega

/-- For a particular record already present at deadline a, any whole-pool
takeover preserves its deadline lower bound until a true release. -/
inductive Held (a : Nat) : Nat → Prop
  | first (d : Nat) (later : a ≤ d) : Held a d
  | moved {d e : Nat} (old : Held a d) (later : d ≤ e) : Held a e

theorem holding_bound {a d : Nat} (hist : Held a d) : a ≤ d := by
  induction hist with
  | first _ later => exact later
  | moved _ later ih => exact Nat.le_trans ih later

/-- A natural trigger has expired by s. Otherwise, a still-live base is
literally included in the new raw window's maximum-deadline calculation. -/
theorem release_gap {a s d : Nat} {bs : List Base} (hist : Held a d)
    (reason : d ≤ s ∨ ∃ b ∈ bs, b.due = d) :
    a ≤ lastDue s bs := by
  have h := holding_bound hist
  rcases reason with timeout | ⟨b,mem,eq⟩
  · have low := due_lower s bs
    omega
  · have low := due_member (s:=s) mem
    omega

theorem archive_no_wait {a s d w : Nat} {bs : List Base}
    (ok : ∀ b ∈ bs, valid s b) (zero : inherited bs + w = 0)
    (hist : Held a d) (reason : d ≤ s ∨ ∃ b ∈ bs, b.due = d) :
    a ≤ s := by
  have h := release_gap hist reason
  have nil := (base_empty ok zero).1
  simpa [nil,lastDue] using h

theorem materialized {bs : List Base} {m w head fee : Nat}
    (take : Capture bs m) (short : head ≤ inherited bs + w)
    (cost : fee ≤ inherited bs + w + head) : fee ≤ 2*m + 2*w := by
  have h := carried_le_old take
  omega

/-- Services are charged once for each raw weight. All other costs in
this flow are materializations. Zero archival reads are billed separately. -/
inductive Flow : Nat → Nat → Nat → Nat → Prop
  | empty : Flow 0 0 0 0
  | step {used minted live work m w fee : Nat} {bs : List Base}
      (past : Flow used minted live work) (available : m ≤ live)
      (take : Capture bs m) (price : fee ≤ 2*(inherited bs + w)) :
      Flow (used+m) (minted+w) (live-m+w) (work+fee+w)

theorem conserved {used minted live work : Nat} (run : Flow used minted live work) :
    used + live = minted ∧ work + 2*live ≤ 5*minted := by
  induction run with
  | empty => omega
  | step _ _ take _ ih =>
    have h := carried_le_old take
    omega

theorem competitive {initial build reads old later used minted live work archive alg : Nat}
    (run : Flow used minted live work) (births : initial ≤ build)
    (oldClass : old ≤ 5*(build-initial)) (lateClass : later ≤ 5*reads)
    (ledger : 5*minted + archive ≤ old + later + 5*initial)
    (physical : alg ≤ work + archive) :
    alg + 2*live ≤ 5*(build+reads) := by
  have h := conserved run
  omega

#print axioms WholeAudit.no_zero_slot
#print axioms WholeAudit.due_upper
#print axioms WholeAudit.inherited_support
#print axioms WholeAudit.base_support
#print axioms WholeAudit.assembled_valid
#print axioms WholeAudit.support_later
#print axioms WholeAudit.file_slots
#print axioms WholeAudit.prefix_funds_base
#print axioms WholeAudit.carried_le_old
#print axioms WholeAudit.release_gap
#print axioms WholeAudit.archive_no_wait
#print axioms WholeAudit.materialized
#print axioms WholeAudit.conserved
#print axioms WholeAudit.competitive
end WholeAudit
namespace WholeAudit

/-- A stored file may contain the base's intact time windows and further
windows in its physical prefix. The same base witness remains available. -/
theorem support_with_prefix {s : Nat} {b : Base} (good : valid s b)
    (extraMass : Nat) (others : List Slot) :
    valid s ⟨b.due,b.mass + extraMass,b.raw ++ others⟩ := by
  refine ⟨good.1, ?_, ?_⟩
  · have h := good.2.1
    simp only
    omega
  · intro t now later
    obtain ⟨a,mem,pay⟩ := good.2.2 t now later
    exact ⟨a,List.mem_append.mpr (Or.inl mem),pay⟩

/-- The first subsequent positive activation of a still-positive version
satisfies release_gap; reissuing it requires the previous window to end. -/
inductive Reissued (a : Nat) : Slot → Prop
  | first {s d w : Nat} {bs : List Base} (hist : Held a d)
      (reason : d ≤ s ∨ ∃ b ∈ bs, b.due = d) :
      Reissued a ⟨lastDue s bs,w⟩
  | again {v u : Slot} (prev : Reissued a v) (done : v.start + v.amount ≤ u.start) :
      Reissued a u

theorem all_gaps {a : Nat} {v : Slot} (route : Reissued a v) :
    a ≤ v.start := by
  induction route with
  | first hist reason => exact release_gap hist reason
  | again _ done ih => omega

structure Charge where
  active : Slot
  left : Nat
  issue : Nat
  amount : Nat

def reaches (q : Charge) (cut tick : Nat) :=
  q.left ≤ cut ∧ cut ≤ q.issue ∧ pays q.active tick

def older (a b : Charge) :=
  b.left ≤ a.issue → Reissued (a.active.start + a.active.amount) b.active

theorem no_pair {cut tick : Nat} {a b : Charge}
    (chain : older a b) (first : reaches a cut tick) (second : reaches b cut tick) :
    False := by
  have h := all_gaps (chain (Nat.le_trans second.1 first.2.1))
  unfold reaches pays at *
  omega

theorem sum_zero {xs : List Charge} (empty : ∀ x ∈ xs, x.amount = 0) :
    (xs.map Charge.amount).sum = 0 := by
  induction xs with
  | nil => simp
  | cons q qs ih =>
    obtain ⟨z,tail⟩ := List.forall_mem_cons.mp empty
    simp [z, ih tail]

/-- Integrating this bound at a fixed old-component cut gives the
second part of the column certificate. Each q.amount is the actual
instantaneous payment in that component, scaled to natural units. -/
theorem second_class {xs : List Charge} {cut tick unitRate : Nat}
    (order : xs.Pairwise older)
    (bounded : ∀ q ∈ xs, q.amount ≤ unitRate ∧
       (0 < q.amount → reaches q cut tick)) :
    (xs.map Charge.amount).sum ≤ unitRate := by
  induction xs with
  | nil => simp
  | cons q qs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp bounded
    obtain ⟨rel,later⟩ := List.pairwise_cons.mp order
    by_cases occupied : 0 < q.amount
    · have none : ∀ x ∈ qs, x.amount = 0 := by
        intro x mem
        by_cases pos : 0 < x.amount
        · exact False.elim (no_pair (rel x mem) (head.2 occupied) ((tail x mem).2 pos))
        · omega
      simp [sum_zero none,head.1]
    · have z : q.amount = 0 := by omega
      simp [z,ih later tail]

theorem second_class_with_archive {xs : List Charge} {cut tick unitRate archive birth : Nat}
    (order : xs.Pairwise older)
    (bounded : ∀ q ∈ xs, q.amount ≤ unitRate ∧
       (0 < q.amount → reaches q cut tick))
    (fits : archive ≤ unitRate)
    (archiveHit : 0 < archive → birth ≤ cut)
    (shield : ∀ q ∈ xs, 0 < archive → birth ≤ q.issue →
         q.active.start + q.active.amount ≤ tick) :
    (xs.map Charge.amount).sum + archive ≤ unitRate := by
  by_cases openNow : 0 < archive
  · have none : ∀ q ∈ xs, q.amount = 0 := by
      intro q mem
      by_cases pos : 0 < q.amount
      · have hit := (bounded q mem).2 pos
        have late := shield q mem openNow (Nat.le_trans (archiveHit openNow) hit.2.1)
        unfold reaches pays at hit
        omega
      · omega
    rw [sum_zero none]
    omega
  · have h := second_class order bounded
    omega

/-- The whole first-class charge to one record cannot exceed its
component-birth weight. In a list of pre-cut activations only the last
can pay after the cut since reissuance requires a completed slot. -/
theorem first_class {xs : List Charge} {cut weight : Nat}
    (done : xs.Pairwise (fun q _ => q.active.start + q.active.amount ≤ cut))
    (bound : ∀ q ∈ xs, q.amount ≤ weight ∧
       (0 < q.amount → cut < q.active.start + q.active.amount)) :
    (xs.map Charge.amount).sum ≤ weight := by
  induction xs with
  | nil => simp
  | cons q qs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp bound
    obtain ⟨prev,rest⟩ := List.pairwise_cons.mp done
    by_cases occupied : 0 < q.amount
    · have only : qs = [] := by
        cases qs with
        | nil => rfl
        | cons a as =>
          have later := head.2 occupied
          have earlier := prev a (by simp)
          omega
      simp [only,head.1]
    · have z : q.amount = 0 := by omega
      simp [z,ih rest tail]

/-- Common-scale per-version lower ledger. If a further round exists
its new nominal is a lower bound for the preceding full-round payment. -/
structure Account where
  nominal : Nat
  payment : Nat
  next : Nat
  funds : next ≤ payment

inductive Accounts : Nat → List Account → Prop
  | empty (w : Nat) : Accounts w []
  | extend {a : Account} {xs : List Account} (tail : Accounts a.next xs) :
      Accounts a.nominal (a::xs)

theorem lower_ledger {birth : Nat} {xs : List Account} (h : Accounts birth xs) :
    (xs.map Account.nominal).sum ≤ birth + (xs.map Account.payment).sum := by
  induction h with
  | empty => simp
  | @extend a _ _ ih =>
    have funds := a.funds
    simp only [List.map_cons, List.sum_cons]
    omega

#print axioms WholeAudit.support_with_prefix
#print axioms WholeAudit.all_gaps
#print axioms WholeAudit.no_pair
#print axioms WholeAudit.second_class
#print axioms WholeAudit.second_class_with_archive
#print axioms WholeAudit.first_class
#print axioms WholeAudit.lower_ledger
end WholeAudit
