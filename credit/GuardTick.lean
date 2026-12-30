import GuardState

/-! One scheduled activation after an optional dead-file sweep. Every
scheduled tick has a legal receipt against the original dual model. -/
namespace Ticket.Machine.Guard

def move (cut : Nat → Bool) (p : Nat → Nat → Nat) (t : Nat) (fresh : IDs)
    (bs : List Bank) := execute t (p t) fresh (prepare cut p t bs)

def event (cut : Nat → Bool) (m : Model) (t : Nat) (fresh : IDs)
    (bs : List Bank) := tag m t fresh (prepare cut m.price t bs)

structure Step (m : Model) (s : Clocks) (t : Nat) (fresh : IDs)
    (before after : List Bank) (e : Event) : Prop where
  ok : Legal m s e
  next : Weak m (e.next m s) (t+1) after
  frame : Demand m t (cover after)
  amount : e.removed ≤ mass (files before)
  balance : mass (files after) ≤ mass (files before)-e.removed+e.size
  charge : Path.charge m 1 t (cover before) (cover after) + debt (t+1) (files after) ≤
    e.written + e.marks.length + debt t (files before)
  reads : (cover after).length + debt (t+1) (files after) ≤
    e.marks.length + debt t (files before)
  count : (cover after).length ≤ (cover before).length + ticket fresh

theorem tick {m : Model} {s : Clocks} {t : Nat} {bs : List Bank} {fresh : IDs}
    (cut : Nat → Bool) (st : Weak m s t bs) (batch : Arrival m t fresh)
    (stop : t < m.horizon) :
    Step m s t fresh bs (move cut m.price t fresh bs) (event cut m t fresh bs) := by
  let kept := prepare cut m.price t bs
  let a := takeAll t fresh kept
  let e := emit m t a
  let out := advance m t fresh kept
  have ok : Weak m s t kept := st.trim cut
  have prune := prepare_removal cut m.price t bs
  obtain ⟨small,low,short⟩ := smaller prune t
  have planned : Plan m s t a := ok.plan batch
  have funds : Funds t fresh (files kept) a := take_funds t fresh kept
  have unique : Unique a := ok.once batch
  have leg : Legal m s e := emit_legal planned unique ok.floor stop
  have cr : Credited m (e.next m s) t (a.root (m.price t) t) a.saved out :=
    planned.assembled (take_backed ok.valid) stop (emit_changed m t s a) unique
  obtain ⟨next,frame⟩ := ok.jump batch stop leg rfl cr
  have origin : ∀ f ∈ a.saved, f ∈ files bs := fun f hf => subset prune (funds.origin f hf)
  have paid := changed cr origin frame.1
  have after := tick_debt (t:=t) (fs:=files out)
    (fun f h => (bank_nonempty cr.state f h).2)
  have due := cr.time
  have before := funds.time
  have money := lease planned
  have nominal := funds.nominal
  change mass (files kept) ≤ mass (files bs) at small
  change debt t (files kept) ≤ debt t (files bs) at low
  change (files kept).length ≤ (files bs).length at short
  change debt t (files out) ≤ ticket a.stacked *
      (a.finish (m.price t) t - t) + debt t a.saved at due
  change Path.charge m 1 t (cover bs) (cover out) ≤ e.written + (files out).length at paid
  change Step m s t fresh bs out e
  refine ⟨leg,next,frame,?_,?_,?_,?_,?_⟩
  · change a.old ≤ mass (files bs)
    omega
  · change mass (files out) ≤ mass (files bs)-a.old+(emit m t a).size
    rw [cr.nominal,emit_size]
    change a.weight (m.price t) + a.carry + mass a.saved ≤ _
    omega
  · change ticket a.stacked * (a.finish (m.price t) t - t) ≤
        a.start - t + e.marks.length at money
    omega
  · change ticket a.stacked * (a.finish (m.price t) t - t) ≤
        a.start - t + e.marks.length at money
    rw [cover,List.length_map]
    omega
  · simp only [cover,List.length_map]
    have first := cr.count
    change (files out).length ≤ ticket a.stacked + a.saved.length at first
    have bound := funds.count
    omega

theorem Step.amortized {m : Model} {s : Clocks} {t : Nat} {bs out : List Bank}
    {fresh : IDs} {e : Event} (step : Step m s t fresh bs out e) :
    Path.charge m 1 t (cover bs) (cover out) + debt (t+1) (files out) + 2*mass (files out) ≤
      5*e.marks.length + debt t (files bs) + 2*mass (files bs) := by
  obtain ⟨_,_,inheritance,extra,bill⟩ := step.ok
  have amount := step.amount
  have balance := step.balance
  have paid := step.charge
  have enough : e.size ≤ e.marks.length := List.length_filter_le _ _
  omega

#print axioms tick
#print axioms Step.amortized
end Ticket.Machine.Guard
