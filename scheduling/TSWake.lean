import TSArrival

/-! Dispatching a mature appointment. Equal wake times are broken in
    favour of the largest cap. Its first sweep takes in all other ties. -/
namespace Ticket.Threshold
open Machine

def nextBox (t : Nat) (p : Pool) : Box :=
  ⟨p.root.ids,renew t p.cap p.root.jobs,p.cap+(done t p.root.jobs).length⟩

def dispatch (t : Nat) (p : Pool) (tail : List Pool) :=
  addMarks (issue t p.cap p.root.jobs) (replan t (nextBox t p) p.rest tail)

def wake (t : Nat) (ps : List Pool) :=
  match order ps with
  | [] => (⟨ps,[]⟩ : Out)
  | p::tail => if p.wake=t then dispatch t p tail else ⟨ps,[]⟩

variable {m : Model} {h : Log} {t : Nat} {ps tail : List Pool} {p : Pool}

theorem PoolOK.renew (ok : PoolOK m h t p) :
    t < (nextBox t p).due ∧ BoxOK m h t t (nextBox t p).due (nextBox t p) := by
  have old := ok.root
  have ready : t ≤ p.cap := Nat.le_trans ok.wake ok.window.2
  have weak : p.cap ≤ (nextBox t p).due := Nat.le_add_right _ _
  constructor
  · by_cases strict : t < p.cap
    · exact Nat.lt_of_lt_of_le strict weak
    have le : p.root.due ≤ t := Nat.le_of_not_gt strict
    have full : done t p.root.jobs = p.root.jobs := by
      apply List.filter_eq_self.mpr
      intro a ha
      exact decide_eq_true (Nat.lt_of_lt_of_le (old.fits.due ready ha) le)
    simp only [nextBox,full]
    have pos := old.positive
    omega
  · refine ⟨Nat.le_trans ready weak,Nat.le_refl _,?_,
      (old.pure.replace ready).weaken weak,old.fits.renewed⟩
    simpa only [nextBox,renew_length] using old.positive

theorem PoolOK.more (ok : PoolOK m h t p) (stop : t < m.horizon) :
    More m h (issue t p.cap p.root.jobs) := by
  have ready := Nat.le_trans ok.wake ok.window.2
  apply stamped_mint (ok.root.pure.stamped ready stop)
  have dist := ((List.filter_append_perm (expired t) p.root.jobs).map tag).symm.nodup
    ok.root.pure.separate
  rw [List.map_append] at dist
  exact (List.pairwise_append.mp dist).1

theorem dispatch_ok (ok : OK m h t ps) (stop : t < m.horizon)
    (nd : (ids (fs ps)).Nodup) (eq : order ps=p::tail) (now : p.wake=t) :
    Action m h t [] ps (dispatch t p tail) ∧ After t (dispatch t p tail).pools := by
  obtain ⟨perm,first⟩ := order_cons eq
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
  obtain ⟨proof,clear⟩ := replan_ok stop future root outer rest inv
  have located : ∀ a ∈ issue t p.cap p.root.jobs, a.issued=t ∧ a.tick<b.due := by
    intro a ha
    obtain ⟨_,start,_,_,hi⟩ := mint_mem ha
    rw [List.length_map] at hi
    exact ⟨start,hi⟩
  refine ⟨⟨proof.close inv (active.more stop) located (fun _ ha => List.mem_append_left _ ha),
    proof.inventory.trans stats.1.symm,?_,?_⟩,clear ?_⟩
  · have limit := proof.count
    rw [List.length_nil,Nat.zero_add,stats.2.1]
    exact limit
  · intro pay small
    have bill := proof.cost pay small
    have credit := active.funds
    rw [now] at credit
    have extra : extras ps=extras (p::tail) := total_perm _ perm
    unfold phi at bill ⊢
    rw [stats.2.2.2.2 pay,stats.2.2.2.1,extra]
    simp only [dispatch,seed,Site.stock,Site.cash,fs_cons,List.nil_append,fee_cons,rent_cons,
      addMarks,List.length_append,issue_length,extras_cons,nextBox] at bill ⊢
    unfold Pool.cap at *
    omega
  · intro q hq
    obtain ⟨mem,far⟩ := free_mem.mp hq
    obtain ⟨least,tie⟩ := first q mem
    have lt : p.cap < q.cap := Nat.lt_of_le_of_lt weak far
    omega

theorem wake_ok (ok : OK m h t ps) (stop : t < m.horizon)
    (nd : (ids (fs ps)).Nodup) :
    Action m h t [] ps (wake t ps) ∧ After t (wake t ps).pools := by
  unfold wake
  cases eq : order ps with
  | nil =>
    refine ⟨Action.wait ok,?_⟩
    change After t ps
    rw [order_nil eq]
    simp [After]
  | cons p tail =>
    simp only
    split
    · exact dispatch_ok ok stop nd eq (by assumption)
    · rename_i late
      refine ⟨Action.wait ok,?_⟩
      obtain ⟨perm,first⟩ := order_cons eq
      have ready := (ok p (perm.mem_iff.mpr List.mem_cons_self)).wake
      change After t ps
      intro q hq
      rcases List.mem_cons.mp (perm.mem_iff.mp hq) with rfl|mem
      · omega
      · have least := (first _ mem).1
        omega

#print axioms dispatch_ok
#print axioms wake_ok
end Ticket.Threshold
