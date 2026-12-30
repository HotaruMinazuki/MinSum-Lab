import Column

/-!
A trace is streamed through three clocks. It is checked from left to
right, with no knowledge of any comparison cover. The unit positions
need not be in a particular order within an activation. They need to
be distinct, paid at most once, and respect service and release clocks.
-/
namespace Ticket

structure Mark where
  x : Nat
  height : Nat
  issued : Nat
  tick : Nat
  zero : Bool
deriving DecidableEq

def Eligible (m : Model) (a : Mark) : Prop :=
  m.born a.x ≤ a.issued ∧ a.issued ≤ a.tick ∧ a.issued < m.horizon ∧
  (a.zero = true → a.tick = a.issued) ∧
  (a.zero = false → a.height < m.price a.issued a.x)

def OnTime (m : Model) (a : Mark) :=
  a.tick < m.horizon ∧ a.height < m.price a.tick a.x

instance (m : Model) (a : Mark) : Decidable (OnTime m a) := by
  unfold OnTime
  infer_instance

/-- Unfinished or devalued units use their single birth coupon. Unlike the
online controller this matching is allowed to know the end of the prefix. -/
def receipt (m : Model) (a : Mark) : Bill :=
  if a.zero then ⟨a.x,a.height,a.issued,a.tick,.archive⟩
  else if OnTime m a then ⟨a.x,a.height,a.issued,a.tick,.service⟩
  else ⟨a.x,a.height,m.born a.x,m.born a.x,.first⟩

theorem receipt_ok {m : Model} {a : Mark} (ok : Eligible m a) :
    Sound m (receipt m a) := by
  obtain ⟨birth,le,lt,z,p⟩ := ok
  by_cases h : a.zero = true
  · have eq := z h
    simp [receipt,h,Sound]
    omega
  · have good := p (Bool.eq_false_iff.mpr h)
    by_cases full : OnTime m a
    · simp [receipt,h,full,Sound,birth,le,full.1,full.2]
    · have mono := m.falling (Nat.le_refl _) birth lt
      simp [receipt,h,full,Sound]
      omega

def Ordered (m : Model) (a b : Mark) : Prop :=
  (a.zero = false → b.zero = false → a.x = b.x →
      a.height = b.height → a.tick < b.issued) ∧
  (a.tick = b.tick → a.issued < m.born b.x)

theorem earlier_paid {m : Model} {a b : Mark}
    (va : Eligible m a) (vb : Eligible m b) (o : Ordered m a b)
    (za : a.zero = false) (zb : b.zero = false)
    (x : a.x = b.x) (h : a.height = b.height) :
    OnTime m a := by
  have strict := o.1 za zb x h
  have before := Nat.le_trans va.1 va.2.1
  have last := vb.2.2.1
  have live := vb.2.2.2.2 zb
  rw [← x, ← h] at live
  have mono := m.falling before (Nat.le_of_lt strict) last
  exact ⟨Nat.lt_trans strict last,Nat.lt_of_lt_of_le live mono⟩

theorem ordered_receipts {m : Model} {a b : Mark}
    (va : Eligible m a) (vb : Eligible m b) (o : Ordered m a b) :
    Apart m (receipt m a) (receipt m b) := by
  have sync := fun h => Or.inl (b := b.issued < m.born a.x) (o.2 h)
  have gap := o.1
  cases za : a.zero <;> cases zb : b.zero
  · by_cases pa : OnTime m a <;> by_cases pb : OnTime m b <;>
      simp [receipt,za,zb,pa,pb,Apart]
    · exact ⟨fun x h => Or.inl (gap za zb x h),sync⟩
    · exact fun x h => pa (earlier_paid va vb o za zb x h)
  · by_cases pa : OnTime m a <;> simp [receipt,za,zb,pa,Apart]
    exact sync
  · by_cases pb : OnTime m b <;> simp [receipt,za,zb,pb,Apart]
    exact sync
  · simp [receipt,za,zb,Apart]
    exact sync

/-- A fence protects every version already born at an activation.
release protects an actual unit against early reissue. The floor is used
to stream one additional mark per occupied archive tick. -/
structure Clocks where
  floor : Nat
  fence : Nat → Nat
  release : Nat → Nat

def blank : Clocks := ⟨0,fun _ => 0,fun _ => 0⟩

def Extends (s t : Clocks) :=
  s.floor ≤ t.floor ∧ (∀ x, s.fence x ≤ t.fence x) ∧
  (∀ x, s.release x ≤ t.release x)

structure Event where
  now : Nat
  due : Nat
  marks : List Mark
  removed : Nat
  carry : Nat
  extra : Nat
  written : Nat

def Event.size (e : Event) := (e.marks.filter (fun a => !a.zero)).length

def Event.next (m : Model) (e : Event) (s : Clocks) : Clocks :=
  ⟨max s.floor (if e.marks.any Mark.zero then e.now+1 else e.now),
    fun x => max (s.fence x) (if m.born x ≤ e.now then e.due else 0),
    fun x => max (s.release x)
      (if e.marks.any (fun a => !a.zero && a.x == x) then e.due else 0)⟩

theorem clocks_grow (m : Model) (e : Event) (s : Clocks) : Extends s (e.next m s) :=
  ⟨Nat.le_max_left _ _, fun _ => Nat.le_max_left _ _, fun _ => Nat.le_max_left _ _⟩

def Ready (m : Model) (s : Clocks) (a : Mark) :=
  Eligible m a ∧ s.floor ≤ a.issued ∧ s.fence a.x ≤ a.tick ∧
  (a.zero = false → s.release a.x ≤ a.issued)

/-- Local, same-event checks. A normal event gives different units of
price different instants, an archive event contains just one sentinel. -/
def Different (a b : Mark) :=
  a.tick ≠ b.tick ∧ (a.x = b.x → a.height ≠ b.height)

def Legal (m : Model) (s : Clocks) (e : Event) : Prop :=
  (∀ a ∈ e.marks, Ready m s a ∧ a.issued = e.now ∧
                     (a.zero = false → a.tick < e.due)) ∧
  e.marks.Pairwise Different ∧ e.carry ≤ e.removed ∧
  e.extra ≤ e.size + e.carry ∧ e.written ≤ e.size + e.carry + e.extra

def Protected (m : Model) (s : Clocks) (a : Mark) :=
  (a.zero = true → a.tick < s.floor) ∧
  (a.zero = false → a.tick < s.release a.x) ∧
  (a.zero = false → ∀ x, m.born x ≤ a.issued → a.tick < s.fence x)

theorem newly_protected {m : Model} {s : Clocks} {e : Event} {a : Mark}
    (ok : Legal m s e) (h : a ∈ e.marks) : Protected m (e.next m s) a := by
  obtain ⟨valid,ma,due⟩ := ok.1 a h
  obtain ⟨birth,ordered,stop,archive,_⟩ := valid.1
  refine ⟨?_,?_,?_⟩
  · intro z
    have active : e.marks.any Mark.zero = true := List.any_eq_true.mpr ⟨a,h,z⟩
    have pay := archive z
    simp only [Event.next,active,if_true]
    omega
  · intro z
    have active : e.marks.any (fun b => !b.zero && b.x == a.x) = true := by
      apply List.any_eq_true.mpr
      exact ⟨a,h,by simp [z]⟩
    simp only [Event.next,active,if_true]
    exact Nat.lt_of_lt_of_le (due z) (Nat.le_max_right _ _)
  · intro z x old
    rw [ma] at old
    simp only [Event.next,old,if_true]
    exact Nat.lt_of_lt_of_le (due z) (Nat.le_max_right _ _)

theorem still_protected {m : Model} {s t : Clocks} {a : Mark}
    (p : Protected m s a) (g : Extends s t) : Protected m t a :=
  ⟨fun z => Nat.lt_of_lt_of_le (p.1 z) g.1,
   fun z => Nat.lt_of_lt_of_le (p.2.1 z) (g.2.2 a.x),
   fun z x old => Nat.lt_of_lt_of_le (p.2.2 z x old) (g.2.1 x)⟩

theorem clocks_separate {m : Model} {s : Clocks} {a b : Mark}
    (p : Protected m s a) (r : Ready m s b) : Ordered m a b := by
  obtain ⟨zero,prev,all⟩ := p
  obtain ⟨v,floor,fence,order⟩ := r
  refine ⟨?_,?_⟩
  · intro za zb x _
    have earlier := prev za
    rw [x] at earlier
    exact Nat.lt_of_lt_of_le earlier (order zb)
  · intro tie
    cases z : a.zero
    · apply Nat.lt_of_not_ge
      intro bad
      have late := all z b.x bad
      omega
    · have earlier := zero z
      have bad := v.2.1
      omega

def marks (es : List Event) := es.flatMap Event.marks

/-- 'live' is nominal mass before the first event. 'tail' is that after
the last event. No total-cost inequality occurs in this definition. -/
inductive Trace (m : Model) : Clocks → Nat → List Event → Nat → Prop
  | stop (s : Clocks) (live : Nat) : Trace m s live [] live
  | step {s : Clocks} {live tail : Nat} {e : Event} {es : List Event}
    (ok : Legal m s e) (available : e.removed ≤ live)
    (later : Trace m (e.next m s) (live-e.removed+e.size) es tail) :
    Trace m s live (e::es) tail

theorem before_all {m : Model} {s : Clocks} {live tail : Nat}
    {a : Mark} {es : List Event}
    (p : Protected m s a) (trace : Trace m s live es tail) :
    ∀ b ∈ marks es, Ordered m a b := by
  induction trace with
  | stop => simp [marks]
  | @step s _ _ e es ok _ _ ih =>
    intro b mem
    change b ∈ (e :: es).flatMap Event.marks at mem
    rcases List.mem_append.mp (List.flatMap_cons ▸ mem) with early | late
    · exact clocks_separate p (ok.1 b early).1
    · exact ih (still_protected p (clocks_grow m e s)) b late

theorem ordered_trace {m : Model} {s : Clocks} {live tail : Nat}
    {es : List Event} (trace : Trace m s live es tail) :
    (marks es).Pairwise (Ordered m) := by
  induction trace with
  | stop => simp [marks]
  | @step s _ _ e es ok _ later ih =>
    change ((e::es).flatMap Event.marks).Pairwise _
    rw [List.flatMap_cons,List.pairwise_append]
    refine ⟨?_,ih,?_⟩
    · refine List.Pairwise.imp ?_ ok.2.1
      intro a b ne
      unfold Ordered
      exact ⟨fun _ _ x h => False.elim (ne.2 x h), fun eq => False.elim (ne.1 eq)⟩
    · intro a aMem
      exact before_all (newly_protected ok aMem) later

theorem eligible_trace {m : Model} {s : Clocks} {live tail : Nat}
    {es : List Event} (trace : Trace m s live es tail) :
    ∀ a ∈ marks es, Eligible m a := by
  induction trace with
  | stop => simp [marks]
  | @step s _ _ e es ok _ _ ih =>
    intro a mem
    change a ∈ (e::es).flatMap Event.marks at mem
    rw [List.flatMap_cons,List.mem_append] at mem
    rcases mem with here|later
    · exact (ok.1 a here).1.1
    · exact ih a later

theorem issue_bound {m : Model} {s : Clocks} {live tail : Nat}
    {es : List Event} (trace : Trace m s live es tail)
    {cs : List Column} (comp : Cover m cs) :
    (marks es).length ≤ cost m cs := by
  have ok := eligible_trace trace
  have order := ordered_trace trace
  have valid : ∀ a ∈ (marks es).map (receipt m), Sound m a := by
    intro a h
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
    exact receipt_ok (ok b hb)
  have sep : ((marks es).map (receipt m)).Pairwise (Apart m) := by
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ order
    intro a b ha hb ord
    exact ordered_receipts (ok a ha) (ok b hb) ord
  simpa using dual m cs _ comp valid sep

#print axioms Ticket.issue_bound
end Ticket
