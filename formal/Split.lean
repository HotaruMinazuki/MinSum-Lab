import RoundGrid

/-! The two coordinates can be bounded simultaneously, against the same
arbitrary (possibly overlapping) cover. This also handles a rounded
comparator on a different numerical grid. -/
namespace Ticket.Machine.Split
open Raw

theorem payment {m : Model} {t : Nat} {s : Clocks} {bs : List Bank} {fresh : IDs}
    (st : State m s t bs) (arr : Arrival m t fresh) (inside : t < m.horizon) :
    let out := advance m t fresh bs
    Path.charge m 1 t (cover bs) (cover out) ≤
      (tag m t fresh bs).written + (cover out).length := by
  let a := takeAll t fresh bs
  have plan := st.plan arr
  have cr := plan.assembled (take_backed st.valid) inside
    (emit_changed m t s a) (st.once arr)
  have step := one_tick st arr inside
  have paid := changed cr (take_funds t fresh bs).origin step.frame.1
  simp only [cover,List.length_map]
  exact paid

theorem ledger {m : Model} {ins : Nat → IDs}
    (arrival : ∀ t, t < m.horizon → Arrival m t (ins t))
    {t n : Nat} {s : Clocks} {bs : List Bank}
    (st : State m s t bs) (stop : t+n ≤ m.horizon) :
    let cs := run m.price ins t bs n
    ∃ es last, Trace m s (mass (files bs)) es last ∧
      Path.totalFrom m 1 t (cover bs) cs ≤ writes es + Path.reads cs ∧
      Path.reads cs ≤ (marks es).length + debt t (files bs) := by
  induction n generalizing t s bs with
  | zero => exact ⟨[],_,Trace.stop _ _,Nat.zero_le _,Nat.zero_le _⟩
  | succ n ih =>
    have inside : t < m.horizon := by omega
    let out := advance m t (ins t) bs
    let e := tag m t (ins t) bs
    let cs := run m.price ins (t+1) out n
    have arr := arrival t inside
    have step : Tick m s t (ins t) bs out e := one_tick st arr inside
    obtain ⟨es,last,trace,wr,rd⟩ := ih step.next (by omega)
    refine ⟨e::es,last,?_,?_,?_⟩
    · rw [step.balance] at trace
      exact Trace.step step.ok step.amount trace
    · change Path.totalFrom m 1 t (cover bs) (cover out::cs) ≤
        writes (e::es) + Path.reads (cover out::cs)
      have due : Path.charge m 1 t (cover bs) (cover out) ≤
          e.written+(cover out).length := payment st arr inside
      have eq : writes (e::es) = e.written + writes es := rfl
      have count : Path.reads (cover out::cs) = (cover out).length + Path.reads cs := rfl
      change Path.totalFrom m 1 (t+1) (cover out) cs ≤ writes es+Path.reads cs at wr
      rw [Path.totalFrom,eq,count]
      omega
    · have num : (marks (e::es)).length = e.marks.length + (marks es).length := by
        simp [marks]
      have gain : (cover out).length + debt (t+1) (files out) ≤
          e.marks.length + debt t (files bs) := Saving.lease_only st arr inside
      change Path.reads cs ≤ (marks es).length + debt (t+1) (files out) at rd
      change (cover out).length+Path.reads cs ≤ (marks (e::es)).length + _
      rw [num]
      omega

theorem columns {p : Path.Input} {ins : Nat → IDs} {q : Nat}
    (pos : 0 < q) (input : Batches p ins)
    {cols : List Column} (comp : Cover (p.grid q pos) cols) :
    Path.build p (online p ins q pos) ≤ 4*cost (p.grid q pos) cols ∧
    Path.reads (online p ins q pos)*q ≤ cost (p.grid q pos) cols := by
  let m := p.grid q pos
  let cs := ticks m (expand q ins)
  have arr := grid_input pos input
  obtain ⟨ok,down,_⟩ := tick_theorem arr (expanded_silent q ins)
  obtain ⟨_,upper,lower⟩ := Path.sample_bound ok down
  obtain ⟨es,last,trace,wr,rd⟩ := ledger arr (n:=m.horizon) (initial m) (Nat.le_of_eq (Nat.zero_add _))
  have dual : (marks es).length ≤ cost m cols := issue_bound trace comp
  have paid := produced_bound trace
  change writes es+2*last ≤ 4*(marks es).length+2*0 at paid
  change Path.total m 1 cs ≤ writes es + Path.reads cs at wr
  rw [Path.total_ticks] at wr
  change Path.reads cs ≤ (marks es).length + 0 at rd
  have lim1 : Path.tickBuild m cs ≤ 4*cost m cols := by omega
  have lim2 : Path.reads cs ≤ cost m cols := by omega
  exact ⟨Nat.le_trans upper lim1,Nat.le_trans lower lim2⟩

theorem grid {p : Path.Input} {ins : Nat → IDs} {q : Nat}
    (pos : 0 < q) (input : Batches p ins)
    {cmp : List Path.Frame} (comp : Path.Original p cmp) :
    Path.build p (online p ins q pos) ≤ 4*Raw.score p q cmp ∧
    Path.reads (online p ins q pos)*q ≤ Raw.score p q cmp := by
  obtain ⟨legal,eq⟩ := Path.grid_bridge pos comp
  have result := columns pos input legal
  rw [eq] at result
  exact result

theorem rounded {xs : List IDs} {p r : Nat → Nat → Nat} {q : Nat} {err : Nat → Nat}
    (pos : 0 < q) (unique : valid xs) (fall : Falling xs p) (low : Falling xs r)
    (step : ∀ i, i < xs.length → ∀ x ∈ arrived xs i, p i x ≤ r i x + err i)
    {cmp : List Path.Frame} (cover : Raw.Covers xs cmp) :
    let a := dynamic xs p fall
    let budget := Raw.score (dynamic xs r low) q cmp + Fuse.debit xs err 0 xs.length
    Path.build a (schedule a xs q pos) ≤ 4*budget ∧
    Path.reads (schedule a xs q pos)*q ≤ budget := by
  let a := dynamic xs p fall
  let b := dynamic xs r low
  have gap : Fuse.Deficit xs a b err := step
  obtain ⟨cols,ok,paid⟩ := Fuse.compressed (p:=a) (r:=b) pos unique rfl gap
    (dynamic_original.mpr cover) (dynamic_original.mpr cover) rfl
  have result := columns pos (dynamic_batches (fall:=fall) unique) ok
  exact ⟨Nat.le_trans result.1 (Nat.mul_le_mul_left 4 paid),Nat.le_trans result.2 paid⟩

theorem rounded_lsm {k : LSM.Schema} {xs : List IDs} {p r : Nat → Nat → Nat}
    {q : Nat} {err : Nat → Nat} (pos : 0 < q) (unique : valid xs) (ord : LSM.Ordered k xs)
    (fall : Falling xs p) (low : Falling xs r)
    (step : ∀ i, i < xs.length → ∀ x ∈ arrived xs i, p i x ≤ r i x + err i)
    {cmp : List Path.Frame} (cover : Raw.Covers xs cmp) :
    let cs := LSM.algorithm k xs p fall q pos
    let budget := LSM.score k r q cmp + Fuse.debit xs err 0 xs.length
    LSM.buildFrom k p 0 [] cs ≤ 4*budget ∧ Path.reads cs*q ≤ budget := by
  have gap : ∀ i, i < xs.length → ∀ x ∈ arrived xs i,
      LSM.down k xs p i x ≤ LSM.down k xs r i x + err i := by
    intro i hi x hx
    unfold LSM.down LSM.charge
    split
    · exact step i hi x hx
    · exact Nat.zero_le _
  have virt := (five_decreasing xs _ (LSM.dropping k fall) q pos unique).1
  obtain ⟨_,write,read⟩ := LSM.projection ord unique fall virt
  have h := rounded pos unique (LSM.dropping k fall) (LSM.dropping k low) gap cover
  have lower := LSM.comparison (k:=k) low cover
  have upper := Nat.add_le_add_right (Nat.add_le_add_right lower (Path.reads cmp*q))
    (Fuse.debit xs err 0 xs.length)
  exact ⟨Nat.le_trans write (Nat.le_trans h.1 (Nat.mul_le_mul_left 4 upper)),
    Nat.le_trans (Nat.mul_le_mul_right q read) (Nat.le_trans h.2 upper)⟩

#print axioms Ticket.Machine.Split.columns
#print axioms Ticket.Machine.Split.grid
#print axioms Ticket.Machine.Split.rounded_lsm
end Ticket.Machine.Split
