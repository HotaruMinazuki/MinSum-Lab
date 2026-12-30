import TrimPack

namespace Ticket.Threshold.Changing
open Machine

variable {m : Model} {h : Log} {t : Nat} {xs : IDs} {ps tail : List Pool} {p : Pool} {z u : Out}

def Writes (m : Model) (t : Nat) (ps : List Pool) (z : Out) :=
  ∀ pay : IDs → Nat, (∀ k, pay k ≤ total (m.price t) k) →
    fee pay (fs z.pools)+extras z.pools ≤ fee pay (fs ps)+extras ps+2*z.marks.length

theorem Writes.wait (m : Model) (t : Nat) (ps : List Pool) : Writes m t ps ⟨ps,[]⟩ := by
  intro pay _
  simp

theorem Writes.then (a : Writes m t ps z) (b : Writes m t z.pools u) :
    Writes m t ps (combine z u) := by
  intro pay small
  have before := a pay small
  have after := b pay small
  simp only [combine,addMarks,List.length_append]
  omega

theorem write_accept (past : older m t h) (input : Arrival m t xs)
    (stop : t<m.horizon) (ok : OK m h t ps)
    (nd : (xs++ids (fs ps)).Nodup)
    (pos : xs ≠ [] → 0 < total (m.price t) xs) :
    Writes m t ps (accept (m.price t) t xs ps) := by
  by_cases void : xs=[]
  · subst xs
    simpa only [accept,if_true] using Writes.wait m t ps
  let b := bornBox (m.price t) t xs
  obtain ⟨future,root⟩ := born_good past input (List.pairwise_append.mp nd).1 (pos void)
  have inv : (ids (b::([]++fs ps))).Nodup := nd
  have proof := packed_replan stop future root ok (by simp) inv
  rw [accept,if_neg void]
  change Writes m t ps (addMarks b.jobs (replan t b [] ps))
  intro pay small
  have estimate := proof pay small
  have cost : pay b.ids ≤ b.jobs.length :=
    Nat.le_trans (small b.ids) (Nat.le_of_eq root.pure.tally)
  have clock : b.due-t=b.jobs.length := by simp [b,bornBox]; omega
  simp only [seed,Site.stock,List.nil_append,fee_cons,addMarks,List.length_append] at estimate ⊢
  unfold b at *
  omega

theorem write_dispatch (ok : OK m h t ps) (stop : t < m.horizon)
    (nd : (ids (fs ps)).Nodup) (eq : order ps=p::tail) (now : p.wake=t) :
    Writes m t ps (dispatch t p tail) := by
  obtain ⟨perm,_⟩ := order_cons eq
  have active := ok p (perm.mem_iff.mpr List.mem_cons_self)
  have outer : OK m h t tail :=
    fun q hq => ok q (perm.mem_iff.mpr (List.mem_cons_of_mem _ hq))
  have fp : (fs ps).Perm (fs (p::tail)) := perm.flatMap_right _
  have stats := stats_perm fp t
  have inv := stats.1.nodup nd
  let b := nextBox t p
  have weak : p.cap ≤ b.due := Nat.le_add_right _ _
  obtain ⟨future,root⟩ := active.renew
  have rest : ∀ f ∈ p.rest, BoxOK m h t t b.due f :=
    fun f hf => (active.all f (List.mem_cons_of_mem _ hf)).weaken active.wake weak
  have proof := packed_replan stop future root outer rest inv
  intro pay small
  have bill := proof pay small
  have credit := active.funds
  rw [now] at credit
  have extra : extras ps=extras (p::tail) := total_perm _ perm
  rw [stats.2.2.2.2 pay,extra]
  simp only [dispatch,seed,Site.stock,fs_cons,List.nil_append,fee_cons,
    addMarks,List.length_append,issue_length,extras_cons,nextBox] at bill ⊢
  unfold Pool.cap at *
  omega

theorem write_wake (ok : OK m h t ps) (stop : t < m.horizon)
    (nd : (ids (fs ps)).Nodup) :
    Writes m t ps (wake t ps) := by
  unfold wake
  cases eq : order ps with
  | nil => exact Writes.wait _ _ _
  | cons p tail =>
    simp only
    split
    · exact write_dispatch ok stop nd eq (by assumption)
    · exact Writes.wait _ _ _

theorem Writes.actual (ok : Writes m t ps z) :
    Path.charge m 1 t (output (fs ps)) (output (fs z.pools)) + extras z.pools ≤
      extras ps+2*z.marks.length+(output (fs z.pools)).length := by
  have recd := ok (newFee (m.price t) (output (fs ps))) (by
    intro k
    unfold newFee
    split <;> omega)
  have zero : fee (newFee (m.price t) (output (fs ps))) (fs ps)=0 := by
    apply Path.sum_zero
    intro f hf
    have seen : Path.Seen f.ids (output (fs ps)) :=
      ⟨f.ids,List.mem_map.mpr ⟨f,hf,rfl⟩,Path.Same.refl _⟩
    simp [newFee,seen]
  rw [zero,actual_fee] at recd
  have eq : Path.filePrice m 1 t = total (m.price t) := by
    funext k
    simp [Path.filePrice,total]
  rw [Path.charge,eq,Nat.mul_one]
  change total (total (m.price t)) _+(output _).length+_ ≤ _
  omega

def credit (m : Model) (t : Nat) (ps : List Pool) :=
  if t < m.horizon then extras ps + reserve m t ps else 0

theorem write_step (st : Inv m t h ps) (input : Arrival m t xs)
    (stop : t<m.horizon) (pos : Positive m) :
    let z := execute (m.price t) t xs ps
    Path.charge m 1 t (output (fs ps)) (output (fs z.pools)) +
      credit m (t+1) (cut (m.price (t+1)) z.pools) ≤ credit m t ps +
      2*z.marks.length + total (m.price t) xs + (output (fs z.pools)).length := by
  have nd : (xs++ids (fs ps)).Nodup := by
    apply contents_unique
    intro x
    rw [st.counted input x]
    split <;> omega
  have alive : xs ≠ [] → 0 < total (m.price t) xs := by
    intro nonempty
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ nonempty
    exact Nat.lt_of_lt_of_le (pos t stop x (Nat.le_of_eq (input.here hx))) (total_mem _ hx)
  have first := accept_ok st.past input stop st.fit nd alive
  let z := execute (m.price t) t xs ps
  have step : Action m h t xs ps z := first.then (wake_ok first.fit stop (first.unique nd)).1
  have pay : Writes m t ps z := (write_accept st.past input stop st.fit nd alive).then
    (write_wake first.fit stop (first.unique nd))
  have past : Here m t z.pools := by
    intro x hx
    have present := tagged hx
    rw [step.inventory.count_eq,st.counted input x] at present
    split at present <;> omega
  have actual := pay.actual
  have value : reserve m t z.pools = total (m.price t) xs + reserve m t ps := by
    rw [reserve,total_perm _ step.inventory,total_join,reserve]
  dsimp only
  rw [credit,credit,if_pos stop]
  split
  · rename_i next
    have kept := down step.fit next past (step.unique nd)
    simp only [reserve,ids_cut] at value kept ⊢
    unfold z at *
    omega
  · unfold z at *
    omega

#print axioms write_accept
#print axioms write_dispatch
#print axioms write_step
end Ticket.Threshold.Changing
