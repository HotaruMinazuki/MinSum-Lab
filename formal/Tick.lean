import Frame

namespace Ticket.Machine

def tag (m : Model) (t : Nat) (xs : IDs) (bs : List Bank) :=
  emit m t (takeAll t xs bs)

def advance (m : Model) (t : Nat) (xs : IDs) (bs : List Bank) :=
  execute t (m.price t) xs bs

theorem emit_size (a : Harvest) (m : Model) (t : Nat) :
    (emit m t a).size = a.weight (m.price t) :=
  a.receipt_size _ _ _ _

theorem lease {m : Model} {t : Nat} {s : Clocks} {a : Harvest}
    (p : Plan m s t a) :
    ticket a.stacked * (a.finish (m.price t) t - t) ≤
      a.start - t + (emit m t a).marks.length := by
  unfold emit
  rw [Harvest.receipt_length _ _ _ _ _ (fun z => (p.none z).2)]
  have age := p.time
  by_cases zero : a.limit (m.price t) = 0
  · simp [Harvest.finish,zero,show t+1-t=1 by omega]
    omega
  · rw [if_neg zero,Harvest.finish,if_neg zero]
    unfold ticket
    split <;> simp only [Nat.zero_mul,Nat.one_mul] <;> omega

theorem next_inventory {m : Model} {t : Nat} {s z : Clocks} {bs : List Bank}
    {fresh : IDs}
    (st : State m s t bs) (batch : Arrival m t fresh)
    (cr : Credited m z t ((takeAll t fresh bs).root (m.price t) t)
      (takeAll t fresh bs).saved (advance m t fresh bs)) :
    Partition m (t+1) (advance m t fresh bs) := by
  intro x
  rw [cr.ids x]
  exact st.counted batch x

theorem read_and_write {m : Model} {s z : Clocks} {t : Nat}
    {bs after : List Bank} {fresh : IDs} {a : Harvest}
    (plan : Plan m s t a) (funds : Funds t fresh (files bs) a)
    (cr : Credited m z t (a.root (m.price t) t) a.saved after)
    (freshOk : Path.Unique (cover after)) :
    Path.charge m 1 t (cover bs) (cover after) + debt (t+1) (files after) ≤
      (emit m t a).written + (emit m t a).marks.length + debt t (files bs) := by
  have paid := changed cr funds.origin freshOk
  have due := cr.time
  have afterOk := tick_debt (t:=t) (fs:=files after)
    (fun f h => (bank_nonempty cr.state f h).2)
  have before := funds.time
  have money := lease plan
  change debt t (files after) ≤ ticket a.stacked *
      (a.finish (m.price t) t - t) + debt t a.saved at due
  change Path.charge m 1 t (cover bs) (cover after) ≤
    (emit m t a).written + (files after).length at paid
  omega

/-- This is a local transition theorem for the executable function.
There is one event even in an empty tick, then zero price/setup if idle.
A newly arrived batch contributes no retiring nominal mass. -/
structure Tick (m : Model) (s : Clocks) (t : Nat) (fresh : IDs)
    (before after : List Bank) (e : Event) : Prop where
  ok : Legal m s e
  next : State m (e.next m s) (t+1) after
  frame : Path.FrameOK m 1 t (cover after)
  amount : e.removed ≤ mass (files before)
  balance : mass (files after) = mass (files before)-e.removed+e.size
  bound : Path.charge m 1 t (cover before) (cover after) + debt (t+1) (files after) ≤
    e.written + e.marks.length + debt t (files before)
  count : (cover after).length ≤ (cover before).length + ticket fresh

theorem one_tick {m : Model} {s : Clocks} {t : Nat} {bs : List Bank} {fresh : IDs}
    (st : State m s t bs) (batch : Arrival m t fresh) (stop : t < m.horizon) :
    Tick m s t fresh bs (advance m t fresh bs) (tag m t fresh bs) := by
  let a := takeAll t fresh bs
  let e := emit m t a
  have plan : Plan m s t a := st.plan batch
  have first : Backed t a := take_backed st.valid
  have funds : Funds t fresh (files bs) a := take_funds t fresh bs
  have unique : Unique a := st.once batch
  have leg : Legal m s e := emit_legal plan unique st.floor stop
  have cr : Credited m (e.next m s) t (a.root (m.price t) t) a.saved
      (advance m t fresh bs) :=
    plan.assembled first stop (emit_changed m t s a) unique
  have pt := next_inventory st batch cr
  have ready := pt.frame cr.state
  have old := funds.nominal
  refine ⟨leg,⟨cr.state,pt,later_floor st.floor (e:=e) rfl,later_unseen st leg rfl⟩,
    ready,?_,?_,read_and_write plan funds cr ready.1,?_⟩
  · change a.old ≤ mass (files bs)
    omega
  · change mass (files (advance m t fresh bs)) =
        mass (files bs)-a.old+(emit m t a).size
    rw [cr.nominal,emit_size]
    change a.weight (m.price t) + a.carry + mass a.saved = _
    omega
  · simp only [cover,List.length_map]
    have out := cr.count
    change (files (advance m t fresh bs)).length ≤ ticket a.stacked+a.saved.length at out
    have count := funds.count
    omega

#print axioms Ticket.Machine.one_tick
end Ticket.Machine
