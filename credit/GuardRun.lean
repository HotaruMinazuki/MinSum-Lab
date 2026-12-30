import GuardTick

/-! Certified tick paths with optional sweeps. Comparison columns can
overlap arbitrarily. The output path must cover every positive row. -/
namespace Ticket.Machine.Guard

def play (cut : Nat → Bool) (p : Nat → Nat → Nat) (ins : Nat → IDs)
    (t : Nat) (bs : List Bank) : Nat → List Path.Frame
  | 0 => []
  | n+1 =>
    let out := move cut p t (ins t) bs
    cover out :: play cut p ins (t+1) out n

def path (cut : Nat → Bool) (m : Model) (ins : Nat → IDs) :=
  play cut m.price ins 0 [] m.horizon

theorem length (cut : Nat → Bool) (p : Nat → Nat → Nat) (ins : Nat → IDs)
    (t : Nat) (bs : List Bank) (n : Nat) :
    (play cut p ins t bs n).length = n := by
  induction n generalizing t bs with
  | zero => rfl
  | succ n ih => rw [play,List.length_cons,ih]

theorem visit {m : Model} {s : Clocks} {t n : Nat} {bs : List Bank}
    {ins : Nat → IDs} {q : Nat} (cut : Nat → Bool) (st : Weak m s t bs)
    (arrival : ∀ u, u < m.horizon → Arrival m u (ins u))
    (silent : Silent q ins) (stop : t+n = m.horizon) :
    let fs := play cut m.price ins t bs n
    Contracts q t (cover bs) fs ∧ ∀ j, j < fs.length → Demand m (t+j) (Path.view fs j) := by
  induction n generalizing t s bs with
  | zero => exact ⟨trivial,by intro j h; contradiction⟩
  | succ n ih =>
    have inside : t < m.horizon := by omega
    have step := tick cut st (arrival _ inside) inside
    obtain ⟨decrease,legal⟩ := ih step.next (by omega)
    simp only [play,Contracts]
    refine ⟨⟨?_,decrease⟩,?_⟩
    · intro h
      have bound := step.count
      rw [show ticket (ins t) = 0 by simp [ticket,silent t h],Nat.add_zero] at bound
      exact bound
    · intro j hj
      cases j with
      | zero => exact step.frame
      | succ j =>
        rw [Path.view_succ,show t+(j+1) = t+1+j by omega]
        exact legal j (Nat.lt_of_succ_lt_succ hj)

theorem valid {m : Model} {ins : Nat → IDs} {q : Nat}
    (cut : Nat → Bool) (arrival : ∀ t, t < m.horizon → Arrival m t (ins t))
    (silent : Silent q ins) :
    let fs := path cut m ins
    fs.length = m.horizon ∧ Path.Within q fs ∧
      ∀ j, j < fs.length → Demand m j (Path.view fs j) := by
  obtain ⟨contracts,legal⟩ := visit cut (weaken (initial m)) arrival silent (n:=m.horizon)
    (Nat.zero_add _)
  exact ⟨length _ _ _ _ _ _,contracts_intra contracts,
    fun j h => by simpa only [Nat.zero_add] using legal j h⟩

/-- A dead file's unused credit is left unspent in the dual trace. -/
theorem ledger {m : Model} {s : Clocks} {t n capacity : Nat} {bs : List Bank}
    {ins : Nat → IDs} (cut : Nat → Bool) (st : Weak m s t bs)
    (arrival : ∀ u, u < m.horizon → Arrival m u (ins u))
    (stop : t+n = m.horizon) (room : mass (files bs) ≤ capacity) :
    let fs := play cut m.price ins t bs n
    ∃ es last, Trace m s capacity es last ∧
      Path.totalFrom m 1 t (cover bs) fs ≤
        5*(marks es).length + debt t (files bs) + 2*mass (files bs) ∧
      Path.reads fs ≤ (marks es).length + debt t (files bs) := by
  induction n generalizing t s bs capacity with
  | zero => exact ⟨[],_,.stop _ _,Nat.zero_le _,Nat.zero_le _⟩
  | succ n ih =>
    have inside : t < m.horizon := by omega
    let e := event cut m t (ins t) bs
    let out := move cut m.price t (ins t) bs
    have step : Step m s t (ins t) bs out e := tick cut st (arrival _ inside) inside
    have avail := step.amount
    have left := step.balance
    have after : mass (files out) ≤ capacity-e.removed+e.size := by omega
    obtain ⟨es,last,trace,paid,probes⟩ := ih step.next (by omega) after
    refine ⟨e::es,last,.step step.ok (by omega) trace,?_⟩
    have count : (marks (e::es)).length = e.marks.length + (marks es).length := by simp [marks]
    have now := step.amortized
    have read := step.reads
    let rest := play cut m.price ins (t+1) out n
    change Path.totalFrom m 1 t (cover bs) (cover out :: rest) ≤ _ ∧
      (cover out).length + Path.reads rest ≤ _
    rw [Path.totalFrom,count]
    change Path.totalFrom m 1 (t+1) (cover out) rest ≤ _ at paid
    change Path.reads rest ≤ _ at probes
    omega

theorem five {m : Model} {ins : Nat → IDs}
    (cut : Nat → Bool) (arrival : ∀ t, t < m.horizon → Arrival m t (ins t))
    {cs : List Column} (comp : Cover m cs) :
    Path.total m 1 (path cut m ins) ≤ 5*cost m cs ∧ Path.reads (path cut m ins) ≤ cost m cs := by
  obtain ⟨es,last,trace,paid,probes⟩ := ledger cut (weaken (initial m)) arrival
    (n:=m.horizon) (capacity:=0) (Nat.zero_add _) (Nat.le_refl _)
  have low := issue_bound trace comp
  change Path.total m 1 (path cut m ins) ≤ 5*(marks es).length + 0 + 2*0 at paid
  change Path.reads (path cut m ins) ≤ (marks es).length + 0 at probes
  omega

#print axioms valid
#print axioms ledger
#print axioms five
end Ticket.Machine.Guard
