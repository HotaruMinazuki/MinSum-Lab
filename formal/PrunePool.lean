import PruneJobs

/-! When a root vanishes, give the first survivor the previous cap.
Deadlines only increase under promotion. No issued slot moves and
the old root's rent covers the increase. -/
namespace Ticket.Threshold.Prune
open Machine Changing

def promote (p : Pool) : List Box → List Pool
  | [] => []
  | f::fs => [⟨{f with due:=p.cap},fs,p.wake,p.bonus⟩]

def purge (w : Nat → Nat) (p : Pool) := promote p (survivors w p.files)

variable {m : Model} {h : Log} {t : Nat} {p : Pool} {ps : List Pool}

theorem safe (good : Loose m h t p) :
    OK m h t (purge (m.price t) p) := by
  have valid := selected good
  unfold purge
  cases eq : survivors (m.price t) p.files with
  | nil => simp [promote,OK]
  | cons f rest =>
    rw [eq] at valid
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp valid
    intro q hq
    rw [promote,List.mem_singleton] at hq
    subst q
    refine ⟨good.wake,?_,?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl|mem
      · exact ⟨Nat.le_trans head.low head.upto,Nat.le_refl _,head.positive,head.pure,
          head.fits.later (Nat.le_refl _) head.upto⟩
      · exact tail b mem
    · change p.cap-p.wake ≤ p.bonus + (done p.wake f.jobs).length
      have enough := good.funds
      by_cases dead : p.root.jobs = []
      · rw [dead] at enough
        simp [done] at enough
        omega
      · have yes : (!p.root.jobs.isEmpty) = true := by simpa
        rw [survivors,Pool.files,List.filter_cons,if_pos yes,List.map_cons,List.cons.injEq] at eq
        rw [← eq.1]
        exact enough

theorem savings (p : Pool) (w : Nat → Nat) (t : Nat) :
    phi t (purge w p) ≤ rent t p.files+p.bonus := by
  have bound : rent t (fs (purge w p)) ≤ rent t p.files := by
    by_cases dead : p.root.jobs = []
    · have eq : survivors w p.files = survivors w p.rest := by
        simp [survivors,Pool.files,dead]
      rw [purge,eq]
      have less := rent_survive w p.rest t
      cases e : survivors w p.rest with
      | nil => simp [promote]
      | cons f rest =>
        rw [e,rent_cons] at less
        simp only [promote,fs_cons,fs_nil,List.append_nil,rent_cons,Pool.files,Pool.cap]
        omega
    · have yes : (!p.root.jobs.isEmpty) = true := by simpa
      have info : survivors w p.files = select w p.root :: survivors w p.rest := by
        rw [survivors,Pool.files,List.filter_cons,if_pos yes,List.map_cons]
        rfl
      rw [purge,info,promote,fs_cons,fs_nil,List.append_nil,rent_cons,Pool.files,rent_cons]
      exact Nat.add_le_add (Nat.le_refl _) (rent_survive _ _ _)
  refine Nat.add_le_add bound ?_
  unfold purge
  cases survivors w p.files <;> simp [promote]

theorem preserved (good : Loose m h t p) :
    jobs (fs (purge (m.price t) p)) = jobs p.files ∧
    ids (fs (purge (m.price t) p)) = (ids p.files).filter (alive (m.price t)) := by
  have kept := ids_survive (m:=m) (t:=t) (xs:=p.files)
    (fun f hf => (good.all f hf).2.2.1.tally)
  have same := jobs_survive (m.price t) p.files
  rw [purge,← same,← kept]
  cases survivors (m.price t) p.files <;> simp [promote]

def prune (w : Nat → Nat) (ps : List Pool) := (cut w ps).flatMap (purge w)

theorem promote_all (good : ∀ p ∈ ps, Loose m h t p) :
    let after := ps.flatMap (purge (m.price t))
    OK m h t after ∧ phi t after ≤ phi t ps ∧ jobs (fs after) = jobs (fs ps) ∧
      ids (fs after) = (ids (fs ps)).filter (alive (m.price t)) := by
  induction ps with
  | nil => simp [OK]
  | cons p ps ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp good
    obtain ⟨ok,less,same,kept⟩ := ih rest
    obtain ⟨j,i⟩ := preserved first
    dsimp only
    rw [List.flatMap_cons]
    refine ⟨?_,?_,?_,?_⟩
    · intro q hq
      rcases List.mem_append.mp hq with left|right
      · exact safe first q left
      · exact ok q right
    · have small := savings p (m.price t) t
      unfold phi at small less ⊢
      rw [fs_add,rent_add,extras_add,extras_cons,fs_cons,rent_cons,rent_add]
      rw [Pool.files,rent_cons] at small
      omega
    · rw [fs_add,jobs_add,j,same,Pool.files]
      simp
    · rw [fs_add,ids_add,i,kept,Pool.files]
      simp

theorem transition (ok : OK m h t ps) (next : t+1 < m.horizon)
    (past : Here m t ps) (nd : (ids (fs ps)).Nodup) (late : After t ps) :
    let w := m.price (t+1)
    let after := prune w ps
    OK m h (t+1) after ∧ phi (t+1) after ≤ phi (t+1) (cut w ps) ∧
      jobs (fs after) = jobs (fs (cut w ps)) ∧
      ids (fs after) = (ids (fs ps)).filter (alive w) := by
  have good := promote_all (ps:=cut (m.price (t+1)) ps)
    (fun _ hp => after_cut ok next past nd late hp)
  rw [ids_cut] at good
  exact good

#print axioms safe
#print axioms savings
#print axioms preserved
#print axioms transition
end Ticket.Threshold.Prune
