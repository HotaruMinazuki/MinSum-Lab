import GuardSample

/-! Integer-grid endpoints with a left-boundary sweep. -/

namespace Ticket.Machine.Guard

def online (p : Path.Input) (ins : Nat → IDs) (q : Nat) (pos : 0 < q) :=
  Path.sample q p.steps (path (boundary q) (p.grid q pos) (expand q ins))

theorem support {p : Path.Input} {ins : Nat → IDs} {q : Nat}
    (pos : 0 < q) (feed : Batches p ins) :
    let fs := path (boundary q) (p.grid q pos) (expand q ins)
    Path.Sparse.Supported (p.grid q pos) fs ∧ Path.Within q fs := by
  obtain ⟨h,d,v⟩ := valid (boundary q) (grid_input pos feed) (expanded_silent q ins)
  exact ⟨⟨h,v⟩,d⟩

theorem accepted {p : Path.Input} {ins : Nat → IDs} {q : Nat}
    (pos : 0 < q) (feed : Batches p ins) :
    Path.Sparse.Accepted p (online p ins q pos) := by
  obtain ⟨h,d⟩ := support pos feed
  exact (Path.Sparse.sample_bound h d).1

theorem basic {p : Path.Input} {ins : Nat → IDs} {q : Nat}
    (pos : 0 < q) (feed : Batches p ins)
    {cmp : List Path.Frame} (comp : Path.Original p cmp) :
    let fs := online p ins q pos
    Path.build p fs + Path.reads fs*q ≤ 5*(Path.build p cmp + Path.reads cmp*q) ∧
    Path.reads fs*q ≤ Path.build p cmp + Path.reads cmp*q := by
  obtain ⟨h,d⟩ := support pos feed
  obtain ⟨legal,eq⟩ := Path.grid_bridge pos comp
  obtain ⟨bill,reads⟩ := five (boundary q) (grid_input pos feed) legal
  rw [eq] at bill reads
  exact ⟨Nat.le_trans (Path.Sparse.sample_total h d) bill,
    Nat.le_trans (Path.Sparse.sample_bound h d).2.2 reads⟩

theorem saved {p : Path.Input} {ins : Nat → IDs} {q : Nat}
    (pos : 0 < q) (feed : Batches p ins) (present : ∃ x, p.born x < p.steps)
    {cmp : List Path.Frame} (comp : Path.Original p cmp) :
    let fs := online p ins q pos
    Path.build p fs + Path.reads fs*q + q ≤ 5*(Path.build p cmp + Path.reads cmp*q) := by
  obtain ⟨h,d⟩ := support pos feed
  obtain ⟨legal,eq⟩ := Path.grid_bridge pos comp
  obtain ⟨i,hi,⟨x,hx⟩,low⟩ := Saving.earliest p.born p.steps present
  have window : Saving.Window (p.grid q pos) (i*q) ((i+1)*q) := by
    refine ⟨Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) pos,
      Nat.mul_le_mul_right q hi,⟨x,congrArg (·*q) hx⟩,?_⟩
    intro y hy
    have lt : p.born y < i+1 := Nat.lt_of_mul_lt_mul_right hy
    exact congrArg (·*q) (Nat.le_antisymm (Nat.le_of_lt_succ lt) (low y))
  have bill := margin window (timely pos i) (grid_input pos feed) legal
  rw [eq,Nat.succ_mul,Nat.add_sub_cancel_left] at bill
  exact Nat.le_trans (Nat.add_le_add_right (Path.Sparse.sample_total h d) q) bill

#print axioms accepted
#print axioms basic
#print axioms saved
end Ticket.Machine.Guard
