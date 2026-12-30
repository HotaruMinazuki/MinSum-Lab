import Saving

/-! Spend only four receipts per unit of the first nonempty query.
The remaining unit is a strict margin independent of the weights. -/
namespace Ticket.Machine.Saving

def reserve (a b t : Nat) := b - max a t
def potential (b t : Nat) (bs : List Bank) :=
  2*mass (files bs) + if t < b then 2*debt t (files bs) else debt t (files bs)

theorem step_bound {m : Model} {a b t : Nat} {s : Clocks}
    {bs : List Bank} {fresh : IDs} (w : Window m a b) (inside : t < m.horizon)
    (st : State m s t bs) (arr : Arrival m t fresh)
    (small : t < b → (cover bs).length ≤ 1) :
    let out := advance m t fresh bs
    Path.charge m 1 t (cover bs) (cover out) + reserve a b t + potential b (t+1) out ≤
      5*(tag m t fresh bs).marks.length + reserve a b (t+1) + potential b t bs := by
  have step := one_tick st arr inside
  let e := tag m t fresh bs
  have enough : e.size ≤ e.marks.length := List.length_filter_le _ _
  have balance := step.balance
  have amount := step.amount
  dsimp only [potential,reserve]
  by_cases early : t < b
  · have bill := early_build w early st arr (small early)
    have lease := lease_only st arr inside
    have gain : b-max a t ≤ b-max a (t+1) + (cover (advance m t fresh bs)).length := by
      by_cases before : t < a
      · omega
      obtain ⟨x,hx⟩ := w.first
      obtain ⟨f,hf,_⟩ := (partition_iff step.next.partition x).mp (by omega)
      have count := List.length_pos_of_mem hf
      omega
    unfold e at enough
    rw [if_pos early]
    split <;> omega
  · have paid := step.bound
    obtain ⟨_,_,inheritance,extra,bill⟩ := step.ok
    unfold e at enough
    rw [if_neg early,if_neg (show ¬t+1 < b by omega)]
    omega

theorem certify_saving {m : Model} {a b : Nat} {ins : Nat → IDs}
    (w : Window m a b) (arrival : ∀ t, t < m.horizon → Arrival m t (ins t))
    {t n : Nat} {s : Clocks} {bs : List Bank}
    (st : State m s t bs) (stop : t+n = m.horizon)
    (small : t < b → (cover bs).length ≤ 1) :
    ∃ es last, Trace m s (mass (files bs)) es last ∧
      Path.totalFrom m 1 t (cover bs) (run m.price ins t bs n) + reserve a b t ≤
        5*(marks es).length + potential b t bs := by
  induction n generalizing t s bs with
  | zero =>
    refine ⟨[],_,Trace.stop _ _,?_⟩
    have ends := w.inside
    rw [run,Path.totalFrom]
    unfold reserve
    omega
  | succ n ih =>
    have inside : t < m.horizon := by omega
    let out := advance m t (ins t) bs
    let e := tag m t (ins t) bs
    have arr := arrival t inside
    have step : Tick m s t (ins t) bs out e := one_tick st arr inside
    have tiny : t+1 < b → (cover out).length ≤ 1 :=
      fun h => after_small w (by omega) st arr (small (by omega))
    obtain ⟨es,last,trace,tail⟩ := ih step.next (by omega) tiny
    refine ⟨e::es,last,?_,?_⟩
    · rw [step.balance] at trace
      exact Trace.step step.ok step.amount trace
    · have gain := step_bound w inside st arr small
      change Path.charge m 1 t (cover bs) (cover out) + reserve a b t +
        potential b (t+1) out ≤ 5*e.marks.length + reserve a b (t+1) + potential b t bs at gain
      have num : (marks (e::es)).length = e.marks.length + (marks es).length := by
        simp [marks]
      change Path.totalFrom m 1 t (cover bs)
        (cover out :: run m.price ins (t+1) out n) + reserve a b t ≤ _
      rw [Path.totalFrom,num]
      omega

theorem tight_grid {p : Path.Input} {ins : Nat → IDs} {q i : Nat}
    (pos : 0 < q) (input : Batches p ins)
    (w : Window (p.grid q pos) (i*q) ((i+1)*q))
    {cmp : List Path.Frame} (comp : Path.Original p cmp) :
    Path.build p (online p ins q pos) + Path.reads (online p ins q pos)*q + q ≤
      5*(Path.build p cmp + Path.reads cmp*q) := by
  let m := p.grid q pos
  have arrival := grid_input pos input
  obtain ⟨ok,down,_⟩ := tick_theorem arrival (expanded_silent q ins)
  obtain ⟨legal,eq⟩ := Path.grid_bridge pos comp
  have sample := Path.sample_total ok down
  obtain ⟨es,last,trace,ledger⟩ := certify_saving w arrival (n:=m.horizon) (initial m)
    (Nat.zero_add _) (fun _ => by decide)
  have dual := issue_bound trace legal
  rw [eq] at dual
  have saved : reserve (i*q) ((i+1)*q) 0 = q := by
    rw [reserve,Nat.add_mul,Nat.one_mul]
    omega
  have nop : potential ((i+1)*q) 0 [] = 0 := by simp [potential,mass,debt]
  rw [saved,nop] at ledger
  change Path.total m 1 (ticks m (expand q ins)) + q ≤ 5*(marks es).length + 0 at ledger
  exact Nat.le_trans (Nat.add_le_add_right sample q)
    (Nat.le_trans ledger (Nat.mul_le_mul_left 5 dual))

theorem earliest (f : Nat → Nat) (m : Nat) (present : ∃ x, f x < m) :
    ∃ i < m, (∃ x, f x = i) ∧ ∀ x, i ≤ f x := by
  induction m with
  | zero =>
    obtain ⟨x,hx⟩ := present
    omega
  | succ m ih =>
    by_cases lower : ∃ x, f x < m
    · obtain ⟨i,h,hit,first⟩ := ih lower
      exact ⟨i,by omega,hit,first⟩
    · have first : ∀ x, m ≤ f x := fun x => Nat.le_of_not_gt fun h => lower ⟨x,h⟩
      obtain ⟨x,hx⟩ := present
      exact ⟨m,by omega,⟨x,Nat.le_antisymm (Nat.le_of_lt_succ hx) (first x)⟩,first⟩

theorem margin {p : Path.Input} {ins : Nat → IDs} {q : Nat}
    (pos : 0 < q) (input : Batches p ins) (present : ∃ x, p.born x < p.steps)
    {cmp : List Path.Frame} (comp : Path.Original p cmp) :
    Path.build p (online p ins q pos) + Path.reads (online p ins q pos)*q + q ≤
      5*(Path.build p cmp + Path.reads cmp*q) := by
  obtain ⟨i,hi,⟨x,hx⟩,low⟩ := earliest p.born p.steps present
  apply tight_grid (i:=i) pos input _ comp
  refine ⟨Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) pos,
    Nat.mul_le_mul_right q hi,⟨x,congrArg (·*q) hx⟩,?_⟩
  intro y hy
  have lt : p.born y < i+1 := Nat.lt_of_mul_lt_mul_right hy
  exact congrArg (·*q) (Nat.le_antisymm (Nat.le_of_lt_succ lt) (low y))

#print axioms Ticket.Machine.Saving.margin
end Ticket.Machine.Saving
