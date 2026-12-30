import TSStage

namespace Ticket.Threshold
open Machine

structure Result where
  store : Store
  charges : Log

def settle (s : Store) (t : Nat) (zs : IDs) (z : Out) : Result :=
  if z.marks=[] then ⟨⟨z.pools,zs⟩,tokenList t zs⟩
  else ⟨⟨affix s.frame t (s.bank t) z zs,[]⟩,z.marks⟩

def advance (w : Nat → Nat) (t : Nat) (xs : IDs) (s : Store) : Result :=
  settle s t (deferred w xs s.pending) (execute w t (entering w xs) s.pools)

structure Settled (m : Model) (t : Nat) (h : Log) (s : Store) (xs : IDs) (r : Result) : Prop where
  state : Stable m (t+1) (h++r.charges) r.store
  quiet : xs=[] → r.store.frame.length ≤ s.frame.length
  issued : More m h r.charges
  cost : Path.charge m 1 t s.frame r.store.frame + r.store.bank (t+1) ≤
    s.bank t + 3*r.charges.length

variable {m : Model} {t : Nat} {h : Log} {s : Store} {xs zs : IDs} {z : Out}

theorem Store.count (s : Store) :
    s.parts.length=(fs s.pools).length + if s.pending=[] then 0 else 1 := by
  unfold Store.parts
  split <;> simp_all

theorem Store.frame_size (s : Store) : s.frame.length=s.parts.length :=
  List.length_map _

theorem Stage.wait (ok : Stage m t h s xs zs z) (past : older m t h)
    (stop : t<m.horizon) (fixed : Static m) (none : z.marks=[]) :
    Settled m t h s xs ⟨⟨z.pools,zs⟩,tokenList t zs⟩ := by
  let u : Store := ⟨z.pools,zs⟩
  have witness := ok.witness.mark stop
  have time : ∀ a ∈ tokenList t zs, a.issued=t := by
    cases zs <;> simp [tokenList,token]
  have fit := ok.safe.fit
  rw [none,List.append_nil] at fit
  obtain ⟨next,decay⟩ := (fit.token ok.later ok.free).tick fixed ok.later
  have counted : ∀ x, (ids u.parts).count x = if m.born x<t+1 then 1 else 0 := by
    rw [Store.all]
    exact ok.inventory
  have zero : total (m.price (t+1)) zs=0 := by rw [fixed (t+1) t,ok.free]
  change Settled m t h s xs ⟨u,tokenList t zs⟩
  refine ⟨⟨next,counted,past.extend witness time,zero,ok.witness.next⟩,?_,witness,?_⟩
  · intro void
    obtain ⟨le,eq⟩ := ok.quiet void
    change u.frame.length ≤ _
    rw [Store.frame_size,Store.frame_size,Store.count,Store.count]
    simp only [u,eq]
    omega
  · have before := ok.funds
    rw [none,List.length_nil] at before
    have now := u.bill s.frame (m:=m) (t:=t) ok.free
    rw [Store.count] at now
    change Path.charge m 1 t s.frame u.frame + phi (t+1) z.pools ≤
      s.bank t + 3*(tokenList t zs).length
    change Path.charge m 1 t s.frame u.frame ≤ bill (m.price t) s.frame (fs z.pools) +
      ((fs z.pools).length + if zs=[] then 0 else 1) at now
    have charged : (if zs=[] then 0 else 1)=(tokenList t zs).length := by
      cases zs <;> simp [tokenList]
    omega

theorem Stage.deliver (ok : Stage m t h s xs zs z) (past : older m t h)
    (fixed : Static m) (marked : z.marks≠[]) :
    Settled m t h s xs ⟨⟨affix s.frame t (s.bank t) z zs,[]⟩,z.marks⟩ := by
  let ps := affix s.frame t (s.bank t) z zs
  let u : Store := ⟨ps,[]⟩
  have ready : Affixed m (h++z.marks) t (s.bank t) s.frame z zs ps :=
    affix_ok (ok.funded marked) ok.safe.fit ok.later ok.nd ok.free ok.funds
  obtain ⟨next,decay⟩ := ready.fit.tick fixed ready.after
  have counted : ∀ x, (ids u.parts).count x=if m.born x<t+1 then 1 else 0 := by
    intro x
    exact (ready.inventory.count_eq x).trans (ok.inventory x)
  change Settled m t h s xs ⟨u,z.marks⟩
  refine ⟨⟨next,counted,past.extend ok.safe.issued ok.safe.time,rfl,
    by simp [u,Witness]⟩,?_,ok.safe.issued,?_⟩
  · intro void
    change u.frame.length ≤ _
    rw [Store.frame_size,Store.frame_size,Store.count s]
    change (fs ps).length ≤ _
    rw [ready.count]
    exact Nat.le_trans (ok.quiet void).1 (Nat.le_add_right _ _)
  · have now := u.bill s.frame (m:=m) (t:=t) rfl
    change Path.charge m 1 t s.frame u.frame ≤
      bill (m.price t) s.frame (fs ps)+(fs ps).length at now
    change Path.charge m 1 t s.frame u.frame+phi (t+1) ps ≤ s.bank t+3*z.marks.length
    have before := ready.funds
    omega

theorem advance_ok (st : Stable m t h s) (input : Arrival m t xs)
    (stop : t<m.horizon) (fixed : Static m) :
    Settled m t h s xs (advance (m.price t) t xs s) := by
  have prep := prepare st input stop
  unfold advance settle
  split
  · exact prep.wait st.past stop fixed (by assumption)
  · exact prep.deliver st.past fixed (by assumption)

#print axioms Stage.wait
#print axioms Stage.deliver
#print axioms advance_ok
end Ticket.Threshold
