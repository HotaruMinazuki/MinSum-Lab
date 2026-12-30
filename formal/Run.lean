import Grid

namespace Ticket.Machine

/-- A complete run from an arbitrary legal intermediate state, including
the actual number of charged files and each change fee. 'Trace' is built
here by induction; it is not an assumption on the controller. -/
theorem certify {m : Model} {q : Nat} {ins : Nat → IDs}
    (arrival : ∀ t, t < m.horizon → Arrival m t (ins t))
    (silent : Silent q ins) {t n : Nat} {s : Clocks} {bs : List Bank}
    (st : State m s t bs) (stop : t+n ≤ m.horizon) :
    let cs := run m.price ins t bs n
    Path.Complete m 1 t cs ∧ Contracts q t (cover bs) cs ∧
    ∃ es last, Trace m s (mass (files bs)) es last ∧
      Path.totalFrom m 1 t (cover bs) cs ≤
        writes es + (marks es).length + debt t (files bs) := by
  induction n generalizing t s bs with
  | zero =>
    exact ⟨True.intro,True.intro,[],_,Trace.stop _ _,Nat.zero_le _⟩
  | succ n ih =>
    have lt : t < m.horizon := by omega
    let out := advance m t (ins t) bs
    let e := tag m t (ins t) bs
    have step : Tick m s t (ins t) bs out e := one_tick st (arrival _ lt) lt
    obtain ⟨legal,down,es,last,trace,tail⟩ := ih step.next (by omega)
    let cs := run m.price ins (t+1) out n
    change Path.Complete m 1 t (cover out :: cs) ∧
      Contracts q t (cover bs) (cover out :: cs) ∧
      ∃ es last, Trace m s (mass (files bs)) es last ∧
        Path.totalFrom m 1 t (cover bs) (cover out :: cs) ≤
          writes es + (marks es).length + debt t (files bs)
    rw [Path.Complete,Contracts]
    refine ⟨⟨step.frame,legal⟩,⟨?_,down⟩,e::es,last,?_,?_⟩
    · intro gap
      have count := step.count
      simpa [silent _ gap,ticket] using count
    · rw [step.balance] at trace
      exact Trace.step step.ok step.amount trace
    · have eqW : writes (e::es) = e.written+writes es := rfl
      have eqM : (marks (e::es)).length = e.marks.length+(marks es).length := by
        simp [marks]
      rw [Path.totalFrom,eqW,eqM]
      have first := step.bound
      change Path.totalFrom m 1 (t+1) (cover out) cs ≤
        writes es+(marks es).length+debt (t+1) (files out) at tail
      omega

def ticks (m : Model) (ins : Nat → IDs) := run m.price ins 0 [] m.horizon

theorem tick_theorem {m : Model} {q : Nat} {ins : Nat → IDs}
    (arrival : ∀ t, t < m.horizon → Arrival m t (ins t))
    (silent : Silent q ins) :
    Path.Legal m 1 (ticks m ins) ∧ Path.Within q (ticks m ins) ∧
    (∀ cs, Cover m cs → Path.total m 1 (ticks m ins) ≤ 5*cost m cs) := by
  obtain ⟨ok,contract,es,last,trace,totalBound⟩ :=
    certify arrival silent (n:=m.horizon) (initial m) (by omega)
  refine ⟨⟨by decide,by simp [ticks],ok⟩,contracts_intra contract,?_⟩
  intro cs comp
  have duality := issue_bound trace comp
  have built := produced_bound trace
  change writes es+2*last ≤ 4*(marks es).length+2*0 at built
  change Path.total m 1 (ticks m ins) ≤ writes es + (marks es).length + 0 at totalBound
  omega

/-- Output at the last tick of each original query. All costs are the
ordinary on-difference build costs and query counts of Path. -/
def online (p : Path.Input) (ins : Nat → IDs) (q : Nat) (pos : 0 < q) :=
  Path.sample q p.steps (ticks (p.grid q pos) (expand q ins))

/-- End-to-end result at any positive integer clock resolution.
p.price is an integer numerator. Divide the monetary inequality by q
to obtain weights p.price/q and unit query charges. -/
theorem five_grid {p : Path.Input} {ins : Nat → IDs} {q : Nat} (pos : 0 < q)
    (input : Batches p ins) :
    Path.Original p (online p ins q pos) ∧
    ∀ cmp, Path.Original p cmp →
      Path.build p (online p ins q pos) + Path.reads (online p ins q pos)*q ≤
        5*(Path.build p cmp + Path.reads cmp*q) := by
  obtain ⟨ok,down,bound⟩ := tick_theorem (grid_input pos input) (expanded_silent q ins)
  obtain ⟨valid,_,_⟩ := Path.sample_bound ok down
  refine ⟨valid,?_⟩
  intro cmp comp
  obtain ⟨legal,eq⟩ := Path.grid_bridge pos comp
  have result := Nat.le_trans (Path.sample_total ok down) (bound _ legal)
  rw [eq] at result
  exact result

/-- The deterministic controller for arbitrary nonincreasing integer
weights. The comparator may overlap, split or re-form on empty batches. -/
theorem five_integer {p : Path.Input} {ins : Nat → IDs} (input : Batches p ins) :
    Path.Original p (online p ins 1 (by decide)) ∧
    ∀ cmp, Path.Original p cmp →
      Path.build p (online p ins 1 (by decide)) + Path.reads (online p ins 1 (by decide)) ≤
        5*(Path.build p cmp + Path.reads cmp) := by
  simpa only [Nat.mul_one] using five_grid (q:=1) (by decide) input

#print axioms Ticket.Machine.causal
#print axioms Ticket.Machine.certify
#print axioms Ticket.Machine.tick_theorem
#print axioms Ticket.Machine.five_grid
#print axioms Ticket.Machine.five_integer
end Ticket.Machine
