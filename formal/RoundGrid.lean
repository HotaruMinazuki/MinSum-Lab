import Compress

/-! A transfer inequality with a finite, per-input precision budget. -/
namespace Ticket.Machine.Saving

theorem tight_columns {p : Path.Input} {ins : Nat → IDs} {q i : Nat}
    (pos : 0 < q) (input : Batches p ins)
    (w : Window (p.grid q pos) (i*q) ((i+1)*q))
    {cols : List Column} (comp : Cover (p.grid q pos) cols) :
    Path.build p (online p ins q pos) + Path.reads (online p ins q pos)*q + q ≤
      5*cost (p.grid q pos) cols := by
  let m := p.grid q pos
  have arrival := grid_input pos input
  obtain ⟨ok,down,_⟩ := tick_theorem arrival (expanded_silent q ins)
  have sample := Path.sample_total ok down
  obtain ⟨es,last,trace,ledger⟩ := certify_saving w arrival (n:=m.horizon) (initial m)
    (Nat.zero_add _) (fun _ => by decide)
  have dual := issue_bound trace comp
  have saved : reserve (i*q) ((i+1)*q) 0 = q := by
    rw [reserve,Nat.add_mul,Nat.one_mul]
    omega
  have nop : potential ((i+1)*q) 0 [] = 0 := by simp [potential,mass,debt]
  rw [saved,nop] at ledger
  change Path.total m 1 (ticks m (expand q ins)) + q ≤ 5*(marks es).length + 0 at ledger
  exact Nat.le_trans (Nat.add_le_add_right sample q)
    (Nat.le_trans ledger (Nat.mul_le_mul_left 5 dual))

theorem margin_columns {p : Path.Input} {ins : Nat → IDs} {q : Nat}
    (pos : 0 < q) (input : Batches p ins) (present : ∃ x, p.born x < p.steps)
    {cols : List Column} (comp : Cover (p.grid q pos) cols) :
    Path.build p (online p ins q pos) + Path.reads (online p ins q pos)*q + q ≤
      5*cost (p.grid q pos) cols := by
  obtain ⟨i,hi,⟨x,hx⟩,low⟩ := earliest p.born p.steps present
  apply tight_columns (i:=i) pos input _ comp
  refine ⟨Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) pos,
    Nat.mul_le_mul_right q hi,⟨x,congrArg (·*q) hx⟩,?_⟩
  intro y hy
  have lt : p.born y < i+1 := Nat.lt_of_mul_lt_mul_right hy
  exact congrArg (·*q) (Nat.le_antisymm (Nat.le_of_lt_succ lt) (low y))
end Ticket.Machine.Saving

namespace Ticket.Fuse
open Machine Machine.Raw

def Room (xs : List IDs) (err : Nat → Nat) (q : Nat) :=
  5*debit xs err 0 xs.length ≤ q

theorem no_debit {xs : List IDs} {err : Nat → Nat}
    (none : ¬∃ x, birth xs x < xs.length) : debit xs err 0 xs.length = 0 := by
  apply Path.sum_zero
  intro i hi
  rw [← List.range_eq_range'] at hi
  have lt := List.mem_range.mp hi
  have empty : arrived xs i = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    exact none ⟨x,Nat.lt_of_le_of_lt ((in_universe lt).mp hx) lt⟩
  simp [empty]

theorem rounded {xs : List IDs} {p r : Nat → Nat → Nat} {q : Nat} {err : Nat → Nat}
    (pos : 0 < q) (unique : valid xs) (fall : Falling xs p) (down : Falling xs r)
    (step : ∀ i, i < xs.length → ∀ x ∈ arrived xs i, p i x ≤ r i x + err i)
    (room : Room xs err q) :
    Raw.Covers xs (schedule (dynamic xs p fall) xs q pos) ∧
    ∀ cmp, Raw.Covers xs cmp →
      Raw.score (dynamic xs p fall) q (schedule (dynamic xs p fall) xs q pos) ≤
      5 * Raw.score (dynamic xs r down) q cmp := by
  refine ⟨(five_decreasing xs p fall q pos unique).1,?_⟩
  intro cmp cover
  let a := dynamic xs p fall
  let b := dynamic xs r down
  have gap : Deficit xs a b err := step
  obtain ⟨cols,ok,paid⟩ := compressed (p:=a) (r:=b) pos unique rfl gap
    (dynamic_original.mpr cover) (dynamic_original.mpr cover) rfl
  have input := dynamic_batches (fall:=fall) unique
  change cost (a.grid q pos) cols ≤ Raw.score b q cmp + debit xs err 0 xs.length at paid
  by_cases hit : ∃ x, birth xs x < xs.length
  · have saved := Saving.margin_columns pos input hit ok
    change Raw.score a q (schedule a xs q pos)+q ≤ 5 * cost (a.grid q pos) cols at saved
    change Raw.score a q (schedule a xs q pos) ≤ 5 * Raw.score b q cmp
    unfold Room at room
    omega
  · rw [no_debit hit,Nat.add_zero] at paid
    obtain ⟨legal,contract,fee⟩ := tick_theorem (grid_input pos input) (expanded_silent q _)
    exact Nat.le_trans (Path.sample_total legal contract)
      (Nat.le_trans (fee _ ok) (Nat.mul_le_mul_left 5 paid))

theorem rounded_lsm {k : LSM.Schema} {xs : List IDs} {p r : Nat → Nat → Nat}
    {q : Nat} {err : Nat → Nat} (pos : 0 < q) (unique : valid xs) (ord : LSM.Ordered k xs)
    (fall : Falling xs p) (low : Falling xs r)
    (step : ∀ i, i < xs.length → ∀ x ∈ arrived xs i, p i x ≤ r i x + err i)
    (room : Room xs err q) :
    Raw.Covers xs (LSM.algorithm k xs p fall q pos) ∧ ∀ cmp, Raw.Covers xs cmp →
      LSM.score k p q (LSM.algorithm k xs p fall q pos) ≤ 5 * LSM.score k r q cmp := by
  have gap : ∀ i, i < xs.length → ∀ x ∈ arrived xs i,
      LSM.down k xs p i x ≤ LSM.down k xs r i x + err i := by
    intro i hi x hx
    unfold LSM.down LSM.charge
    split
    · exact step i hi x hx
    · exact Nat.zero_le _
  obtain ⟨good,bound⟩ := rounded pos unique (LSM.dropping k fall) (LSM.dropping k low) gap room
  obtain ⟨validOut,write,read⟩ := LSM.projection ord unique fall good
  refine ⟨validOut,?_⟩
  intro cmp comp
  exact Nat.le_trans (Nat.add_le_add write (Nat.mul_le_mul_right _ read))
    (Nat.le_trans (bound cmp comp) (Nat.mul_le_mul_left 5
      (Nat.add_le_add (LSM.comparison (k:=k) low comp) (Nat.le_refl _))))

#print axioms Ticket.Fuse.rounded
#print axioms Ticket.Fuse.rounded_lsm
end Ticket.Fuse
