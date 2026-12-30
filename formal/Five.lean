import Tickets

/-!
Integrate the actual file count, the nominal ledger and the arbitrary
offline cover inequality. No comparison to a restricted optimum enters
the statement. The time grid may be arbitrarily fine.
-/
namespace Ticket

def writes (es : List Event) := (es.map Event.written).sum

theorem produced_bound {m : Model} {s : Clocks} {live tail : Nat}
    {es : List Event} (trace : Trace m s live es tail) :
    writes es + 2*tail ≤ 4*(marks es).length + 2*live := by
  induction trace with
  | stop => simp [writes,marks]
  | @step s live tail e es ok available _ ih =>
    obtain ⟨_,_,inheritance,chosen,bill⟩ := ok
    have card : e.size ≤ e.marks.length := List.length_filter_le _ _
    have num : (marks (e::es)).length = e.marks.length + (marks es).length := by
      simp [marks]
    have add : writes (e::es) = e.written + writes es := by simp [writes]
    rw [num,add]
    omega

/-- A file at an instant is identified by its held service units, one of
which is selected as the current witness. The archive uses a zero mark. -/
structure File where
  units : List Mark
  witness : Mark

def Holds (xs : List Mark) (t : Nat) (f : File) :=
  f.witness ∈ f.units ∧ f.witness ∈ xs ∧ f.witness.tick = t

def Separate (a b : File) := ∀ x ∈ a.units, x ∉ b.units

structure Reading (m : Model) (es : List Event) where
  files : Nat → List File
  charged : Nat → Nat
  -- The query count is taken after possible physical merges in the step.
  endpoint : ∀ t, t < m.horizon → charged t ≤ (files t).length
  supported : ∀ t, t < m.horizon → ∀ f ∈ files t, Holds (marks es) t f
  separate : ∀ t, t < m.horizon → (files t).Pairwise Separate

def serving (xs : List Mark) (t : Nat) :=
  xs.filter (fun a => a.tick == t)

theorem at_one_tick {m : Model} {es : List Event} (r : Reading m es)
    (t : Nat) (h : t < m.horizon) :
    r.charged t ≤ (serving (marks es) t).length := by
  apply Nat.le_trans (r.endpoint t h)
  apply capacity File.witness
  · intro x mem
    have held := r.supported t h x mem
    exact List.mem_filter.mpr ⟨held.2.1,beq_iff_eq.mpr held.2.2⟩
  · refine List.Pairwise.imp_of_mem ?_ (r.separate t h)
    intro a b ma mb sep eq
    have ha := (r.supported t h a ma).1
    have hb := (r.supported t h b mb).1
    rw [eq] at ha
    exact sep b.witness ha hb

theorem remaining (xs : List Mark) {i j : Nat} (diff : i ≠ j) :
    serving (xs.filter (fun a => !(a.tick == i))) j = serving xs j := by
  induction xs with
  | nil => simp [serving]
  | cons a as ih =>
    by_cases x : a.tick = i
    · simp [serving,List.filter_cons,x,diff] at *
      exact ih
    · have allowed : (!(a.tick == i)) = true := by simp [x]
      rw [List.filter_cons_of_pos (p:=fun b : Mark => !(b.tick == i)) (a:=a) allowed]
      unfold serving at *
      rw [List.filter_cons,List.filter_cons]
      split <;> simp [ih]

theorem integrate (ticks : List Nat) (xs : List Mark) (r : Nat → Nat)
    (unique : ticks.Nodup)
    (bound : ∀ t ∈ ticks, r t ≤ (serving xs t).length) :
    (ticks.map r).sum ≤ xs.length := by
  induction ticks generalizing xs with
  | nil => simp
  | cons t ts ih =>
    obtain ⟨no,after⟩ := List.nodup_cons.mp unique
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp bound
    let ys := xs.filter (fun a => !(a.tick == t))
    have later : ∀ u ∈ ts, r u ≤ (serving ys u).length := by
      intro u mem
      have diff : t ≠ u := by intro eq; exact no (eq.symm ▸ mem)
      unfold ys
      rw [remaining xs diff]
      exact rest u mem
    have last := ih ys after later
    have all := split_count xs (fun a => a.tick == t)
    change (serving xs t).length + ys.length = _ at all
    simp only [List.map_cons,List.sum_cons]
    omega

def reads {m : Model} {es : List Event} (r : Reading m es) :=
  ((List.range m.horizon).map r.charged).sum

theorem reading_bound {m : Model} {es : List Event} (r : Reading m es) :
    reads r ≤ (marks es).length := by
  apply integrate _ _ _ List.nodup_range
  intro t mem
  exact at_one_tick r t (List.mem_range.mp mem)

/-- Complete finite-grid trace theorem. No additive term. 'actual' may
exclude intermediate builds already covered by the event charges. -/
theorem five {m : Model} {es : List Event} {live actual : Nat}
    (trace : Trace m blank 0 es live) (written : actual ≤ writes es)
    (r : Reading m es) {cs : List Column} (comp : Cover m cs) :
    actual + reads r + 2*live ≤ 5*cost m cs := by
  have lower := issue_bound trace comp
  have build := produced_bound trace
  have read := reading_bound r
  omega

#print axioms Ticket.produced_bound
#print axioms Ticket.reading_bound
#print axioms Ticket.five
end Ticket
