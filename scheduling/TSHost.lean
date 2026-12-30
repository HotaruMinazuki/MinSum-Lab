import TSCausal

/-! A nonempty replan always pays for at least one full output file
    when the old root is reused. If an actual merge changes a file, the
    usual change bill already covers it. Otherwise use this reserve. -/
namespace Ticket.Threshold
open Machine

def Funded (t budget : Nat) (z : Out) :=
  ∃ f ∈ fs z.pools, f.jobs.length + phi t z.pools ≤ budget + 3*z.marks.length

variable {m : Model} {h : Log} {t l n : Nat} {a : Site} {z : Out}

theorem Funded.more {b c : Nat} (paid : Funded t b z) (inc : b≤c) : Funded t c z := by
  obtain ⟨f,hf,fe⟩ := paid
  exact ⟨f,hf,by omega⟩

theorem ReadySite.paid_box (ok : ReadySite m h t l a) :
    (a.made t).jobs.length + ((a.made t).due-t)+a.certain t ≤
      a.base.due-t+rent t a.locked+3*(a.issued t).length := by
  have bill := ok.pack_fee (total (m.price t)) (fun _ => Nat.le_refl _)
  simpa only [Site.made,renew_length,ok.pure.tally] using bill

theorem ReadySite.paid_finish (ok : ReadySite m h t l a)
    (enough : a.base.jobs.length ≤ a.base.due-t) (f : Nat) :
    Funded t (a.cash t) (a.finish t f) := by
  rw [Site.finish]
  split
  · refine ⟨a.base,List.mem_cons_self,?_⟩
    simp only [Site.cash,Site.stock,phi,fs_cons,rent_cons,rent_add,extras_cons,List.nil_append]
    omega
  · refine ⟨a.made t,List.mem_cons_self,?_⟩
    have bill := ok.paid_box
    simp only [Site.cash,Site.stock,phi,fs_cons,rent_cons,rent_add,extras_cons,List.cons_append]
    omega

theorem ReadySite.paid_attach (ok : ReadySite m h t l a)
    (enough : a.base.jobs.length ≤ a.base.due-t)
    {p : Pool} {ps : List Pool} (perm : a.outer.Perm (p::ps)) :
    Funded t (a.cash t) (a.attach t p ps) := by
  have rentEq : rent t (fs a.outer) = rent t (fs (p::ps)) :=
    (stats_perm (perm.flatMap_right Pool.files) t).2.2.2.1
  have extra : extras a.outer=extras (p::ps) := total_perm _ perm
  unfold Site.attach
  by_cases empty : a.locked=[]
  · refine ⟨a.base,?_,?_⟩
    · simp
    · simp only [Site.cash,Site.stock,phi,rentEq,extra,fs_cons,rent_cons,rent_add,extras_cons,
        List.cons_append,empty,if_true,List.nil_append]
      omega
  · refine ⟨a.made t,?_,?_⟩
    · simp [empty]
    · have bill := ok.paid_box
      simp only [Site.cash,Site.stock,phi,rentEq,extra,fs_cons,rent_cons,rent_add,extras_cons,
        List.cons_append,if_neg empty,List.nil_append]
      omega

theorem ReadySite.paid_plan (ok : ReadySite m h t l a) (stop : t<m.horizon)
    (enough : a.base.jobs.length ≤ a.base.due-t) (n : Nat) :
    Funded t (a.cash t) (plan t a n) := by
  induction n generalizing a l with
  | zero => exact ok.paid_finish enough _
  | succ n ih =>
    have rule := pick_ok (a.gap t) a.todo a.outer
    rw [plan]
    cases eq : pick (a.gap t) a.todo a.outer with
    | stop => exact ok.paid_finish enough _
    | park p others =>
      rw [eq,Choice] at rule
      exact ok.paid_attach enough rule.1
    | take x tail =>
      rw [eq,Choice] at rule
      obtain ⟨perm,_,before,wake⟩ := rule
      have grown := (ok.grow stop perm before wake).1
      have cash : (a.grow t x tail).cash t ≤ a.cash t := by
        apply Nat.le_trans (sweep_cost (rawGrow a x tail) t)
        have eq := (stats_perm (grow_stock perm) t).2.2.2.1
        rw [Site.cash,Site.cash,eq]
        exact Nat.le_refl _
      apply Funded.more _ cash
      dsimp only
      split
      · exact grown.paid_finish enough _
      · exact ih grown enough

theorem paid_replan {b : Box} {xs : List Box} {ps : List Pool}
    (stop : t<m.horizon) (late : t<b.due) (core : BoxOK m h t t b.due b)
    (outer : OK m h t ps) (rest : ∀ f ∈ xs, BoxOK m h t t b.due f)
    (once : (ids (b::(xs++fs ps))).Nodup) (enough : b.jobs.length ≤ b.due-t) :
    Funded t ((seed b xs ps).cash t) (replan t b xs ps) := by
  have start : ReadySite m h t t (seed b xs ps) := by
    refine ⟨Nat.le_refl _,late,core,?_,?_,?_,outer,?_,once⟩
    · simp [seed]
    · simp [Stamped,Site.issued,seed,issue,done,Mint]
    · simpa [Site.E,seed,done] using rest
    · exact fun p hp => (outer p hp).wake
  apply Funded.more _ (sweep_cost (seed b xs ps) t)
  exact start.sweep_ok.1.paid_plan stop enough _

theorem paid_wake {ps : List Pool} (ok : OK m h t ps) (stop : t < m.horizon)
    (nd : (ids (fs ps)).Nodup) (issued : wake t ps ≠ ⟨ps,[]⟩) :
    Funded t (phi t ps) (wake t ps) := by
  unfold wake at issued ⊢
  cases eq : order ps with
  | nil => simp [eq] at issued
  | cons p tail =>
    simp only [eq] at issued
    simp only
    split
    · rename_i now
      obtain ⟨perm,_⟩ := order_cons eq
      have active := ok p (perm.mem_iff.mpr List.mem_cons_self)
      have outer : OK m h t tail :=
        fun q hq => ok q (perm.mem_iff.mpr (List.mem_cons_of_mem _ hq))
      have fp : (fs ps).Perm (fs (p::tail)) := perm.flatMap_right _
      have stats := stats_perm fp t
      have inv := stats.1.nodup nd
      have weak : p.cap ≤ (nextBox t p).due := Nat.le_add_right _ _
      obtain ⟨future,root⟩ := active.renew
      have rest : ∀ f ∈ p.rest, BoxOK m h t t (nextBox t p).due f :=
        fun f hf => (active.all f (List.mem_cons_of_mem _ hf)).weaken active.wake weak
      have enough : (nextBox t p).jobs.length ≤ (nextBox t p).due-t := by
        have room : (left t p.root.jobs).length ≤ p.cap-t :=
          active.root.fits _ (Nat.le_refl _)
        have all := volume t p.root.jobs
        have early : t ≤ p.cap := Nat.le_trans active.wake active.window.2
        simp only [nextBox,renew_length]
        omega
      obtain ⟨f,hf,bill⟩ := paid_replan stop future root outer rest inv enough
      refine ⟨f,hf,?_⟩
      have credit := active.funds
      rw [now] at credit
      have extra : extras ps=extras (p::tail) := total_perm _ perm
      unfold phi at bill ⊢
      rw [stats.2.2.2.1,extra]
      simp only [dispatch,seed,Site.stock,Site.cash,fs_cons,List.nil_append,rent_cons,
        addMarks,List.length_append,issue_length,extras_cons,nextBox] at bill ⊢
      unfold Pool.cap at *
      omega
    · rename_i no
      simp [no] at issued

theorem paid_accept {ps : List Pool} {xs : IDs}
    (past : older m t h) (input : Arrival m t xs)
    (stop : t<m.horizon) (ok : OK m h t ps)
    (nd : (xs++ids (fs ps)).Nodup)
    (pos : xs ≠ [] → 0 < total (m.price t) xs)
    (issued : (accept (m.price t) t xs ps).marks ≠ []) :
    Funded t (phi t ps) (accept (m.price t) t xs ps) := by
  have ne : xs≠[] := by
    intro void
    simp [accept,void] at issued
  let b := bornBox (m.price t) t xs
  have distinct := (List.pairwise_append.mp nd).1
  obtain ⟨future,root⟩ := born_good past input distinct (pos ne)
  have inv : (ids (b::([]++fs ps))).Nodup := nd
  have clock : b.due-t=b.jobs.length := by simp [b,bornBox]; omega
  obtain ⟨f,hf,bill⟩ :=
    paid_replan stop future root ok (by simp) inv (Nat.le_of_eq clock.symm)
  rw [accept,if_neg ne]
  refine ⟨f,hf,?_⟩
  simp only [seed,Site.stock,Site.cash,List.nil_append,rent_cons,
    addMarks,List.length_append,phi] at bill ⊢
  unfold b at *
  omega

theorem paid_execute {ps : List Pool} {xs : IDs}
    (past : older m t h) (input : Arrival m t xs)
    (stop : t<m.horizon) (ok : OK m h t ps)
    (nd : (xs++ids (fs ps)).Nodup)
    (pos : xs ≠ [] → 0 < total (m.price t) xs)
    (issued : (execute (m.price t) t xs ps).marks ≠ []) :
    Funded t (phi t ps) (execute (m.price t) t xs ps) := by
  let z := accept (m.price t) t xs ps
  have first : Action m h t xs ps z := accept_ok past input stop ok nd pos
  have zero : ∀ js, fee (fun _ => 0) js=0 := by
    intro js
    exact Path.sum_zero _ _ (by simp)
  change (combine z (wake t z.pools)).marks ≠ [] at issued
  change Funded _ _ (combine z (wake t z.pools))
  by_cases no : wake t z.pools=⟨z.pools,[]⟩
  · have eq : combine z (wake t z.pools)=z := by simp [combine,no,addMarks]
    rw [eq] at issued ⊢
    exact paid_accept past input stop ok nd pos issued
  obtain ⟨f,hf,bill⟩ := paid_wake first.fit stop (first.unique nd) no
  have prefixBill := first.funds (fun _ => 0) (fun _ => Nat.zero_le _)
  simp only [zero] at prefixBill
  refine ⟨f,hf,?_⟩
  simp only [combine,addMarks,List.length_append]
  omega

#print axioms paid_execute
#print axioms paid_replan
#print axioms paid_wake
end Ticket.Threshold
