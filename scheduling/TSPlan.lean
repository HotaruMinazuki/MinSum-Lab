import TSEnd

namespace Ticket.Threshold
open Machine

variable {m : Model} {h : Log} {t l n : Nat} {a : Site}

theorem ReadySite.extreme (ok : ReadySite m h t l a)
    {x : Box} (mem : x ∈ a.todo)
    (reach : a.base.due ≤ x.due + rent t (a.locked++[x])) : t<x.due := by
  apply Nat.lt_of_not_ge
  intro notLater
  have old := (ok.todo x mem).low
  have zero : rent t a.locked=0 := by
    apply Path.sum_zero
    intro y hy
    have low := (ok.locked y hy).2
    change y.due-t=0
    omega
  rw [rent_add,rent_cons,rent_nil,zero] at reach
  have future := ok.future
  omega

theorem ReadySite.plan_ok (stop : t<m.horizon) (ok : ReadySite m h t l a)
    (out : Away a t) (room : l+rent t a.locked < a.base.due)
    (fuel : a.fuel < n) : Solved m h t a (plan t a n) := by
  induction n generalizing a l with
  | zero => omega
  | succ n ih =>
    have rule := pick_ok (a.gap t) a.todo a.outer
    rw [plan]
    cases eq : pick (a.gap t) a.todo a.outer with
    | stop =>
      rw [eq,Choice] at rule
      by_cases empty : a.locked=[]
      · have no : a.todo=[] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro b hb
          have lt := rule.1 b hb
          have small := (ok.todo b hb).upto
          simp [Site.E,Site.gap,empty,done] at lt small
          omega
        exact ok.solo out _ empty no
      · have earliest := ok.time
        have bounds : l ≤ a.gap t ∧ t < a.gap t ∧
            a.gap t + rent t a.locked = a.base.due := by unfold Site.gap; omega
        exact ok.complete out empty bounds.2.1 bounds.1 (by omega) (by omega)
          (fun f hf => Nat.le_of_lt (rule.1 _ hf)) rule.2
          (ok.low_room bounds.1 (by omega))
    | park p others =>
      rw [eq,Choice] at rule
      obtain ⟨perm,before,early,_⟩ := rule
      unfold Site.gap at before
      exact ok.attach out perm (by omega) early
    | take x tail =>
      rw [eq,Choice] at rule
      obtain ⟨perm,first,before,wake⟩ := rule
      have mem := perm.mem_iff.mpr List.mem_cons_self
      have same : (a.grow t x tail).base.due = a.base.due := rfl
      obtain ⟨new,outer⟩ := ok.grow stop perm before wake
      apply Solved.shrink (x:=x) (ys:=tail) _ perm
      dsimp only
      split
      · rename_i reach
        have lt := ok.extreme mem reach
        have fit := ok.high_room (ys:=tail) mem
        have xDue := (ok.todo x mem).low
        unfold Site.gap at first
        apply new.complete outer (f:=x.due) _ lt (Nat.le_refl _) (by omega) reach
          (fun f hf => (new.todo f hf).low) new.floor (fit (by omega))
        change a.locked++[x] ≠ []
        simp
      · rename_i notYet
        have count := grow_count t perm
        exact ih new outer (by omega) (by omega)

def seed (b : Box) (xs : List Box) (ps : List Pool) : Site := ⟨b,[],xs,ps⟩

theorem replan_ok {b : Box} {xs : List Box} {ps : List Pool}
    (stop : t<m.horizon) (late : t<b.due) (core : BoxOK m h t t b.due b)
    (outer : OK m h t ps) (rest : ∀ f ∈ xs, BoxOK m h t t b.due f)
    (once : (ids (b::(xs++fs ps))).Nodup) :
    Solved m h t (seed b xs ps) (replan t b xs ps) ∧
    (After t (free b.due ps) → After t (replan t b xs ps).pools) := by
  have start : ReadySite m h t t (seed b xs ps) := by
    refine ⟨Nat.le_refl _,late,core,?_,?_,?_,outer,?_,once⟩
    · simp [seed]
    · simp [Stamped,Site.issued,seed,issue,done,Mint]
    · simpa [Site.E,seed,done] using rest
    · exact fun p hp => (outer p hp).wake
  obtain ⟨state,out⟩ := start.sweep_ok
  have finish : Solved m h t (sweep (seed b xs ps) t) (replan t b xs ps) :=
    state.plan_ok stop out (by simpa [sweep,seed,site] using late) (Nat.lt_succ_self _)
  exact ⟨finish.unsweep,finish.clear⟩

#print axioms ReadySite.plan_ok
#print axioms replan_ok
end Ticket.Threshold
