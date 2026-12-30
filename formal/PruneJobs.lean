import TrimTick

/-! Remove zero-price version IDs from the live-only scheduler.
This module does not change the historical-cover controller. -/
namespace Ticket.Threshold.Prune
open Machine Changing

def alive (w : Nat → Nat) (x : Nat) := decide (0 < w x)
def select (w : Nat → Nat) (f : Box) : Box := {f with ids := f.ids.filter (alive w)}
def survivors (w : Nat → Nat) (xs : List Box) :=
  (xs.filter fun f => !f.jobs.isEmpty).map (select w)

variable {m : Model} {h : Log} {t : Nat} {p : Pool} {ps : List Pool}

structure Loose (m : Model) (h : Log) (t : Nat) (p : Pool) : Prop where
  wake : t ≤ p.wake
  all : ∀ f ∈ p.files, p.wake ≤ f.due ∧ f.due ≤ p.cap ∧
    Pure m h t p.cap f.ids f.jobs ∧ Room t f.due f.jobs
  funds : p.cap-p.wake ≤ p.bonus + (done p.wake p.root.jobs).length

theorem after_cut (ok : OK m h t ps) (next : t+1 < m.horizon)
    (past : Here m t ps) (nd : (ids (fs ps)).Nodup) (late : After t ps)
    (hp0 : p ∈ cut (m.price (t+1)) ps) : Loose m h (t+1) p := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hp0
  have good := ok p hp
  refine ⟨late p hp,?_,?_⟩
  · intro f hf
    change f ∈ p.files.map (trim (m.price (t+1))) at hf
    obtain ⟨f,mem,rfl⟩ := List.mem_map.mp hf
    have here : f ∈ fs ps := List.mem_flatMap.mpr ⟨p,hp,mem⟩
    have old := good.all f mem
    refine ⟨old.low,old.upto,thin_pure (xs:=f.ids) (js:=f.jobs) old.pure (file_unique nd here) ?_,?_⟩
    · intro x hx
      exact m.falling (past x (ids_mem here hx)) (Nat.le_succ _) next
    · intro v hv
      exact Nat.le_trans (thin_before _ _ _) (old.fits _ (by omega))
  · have enough := good.funds
    simp only [Pool.cap,revise,trim] at enough ⊢
    omega

theorem filter_total (w : Nat → Nat) (xs : IDs) :
    total w (xs.filter (alive w)) = total w xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases pos : 0 < w x
    · rw [List.filter_cons,if_pos (show alive w x = true by simp [alive,pos]),total_cons,
        total_cons,ih]
    · rw [List.filter_cons,if_neg (show alive w x ≠ true by simp [alive,pos]),total_cons,ih]
      omega

theorem selected (good : Loose m h t p) :
    ∀ f ∈ survivors (m.price t) p.files, BoxOK m h t p.wake p.cap f := by
  intro f hf
  obtain ⟨f,mem,rfl⟩ := List.mem_map.mp hf
  obtain ⟨member,pos⟩ := List.mem_filter.mp mem
  obtain ⟨l,r,u,v⟩ := good.all f member
  have nonempty : f.jobs ≠ [] := by simpa using pos
  refine ⟨l,r,(by change 0 < f.jobs.length; cases e : f.jobs; exact False.elim (nonempty e); exact Nat.zero_lt_succ _),?_,v⟩
  refine ⟨?_,u.separate,?_,u.earlier,u.guard⟩
  · change total (m.price t) (f.ids.filter (alive (m.price t))) = f.jobs.length
    rw [filter_total,u.tally]
  · intro a ha
    obtain ⟨here,below,age⟩ := u.member a ha
    refine ⟨List.mem_filter.mpr ⟨here,?_⟩,below,age⟩
    simp only [alive,decide_eq_true_eq]
    omega

theorem jobs_survive (w : Nat → Nat) (xs : List Box) :
    jobs (survivors w xs) = jobs xs := by
  induction xs with
  | nil => rfl
  | cons f xs ih =>
    by_cases empty : f.jobs = []
    · simp [survivors,empty] at ih ⊢
      exact ih
    · have yes : (!f.jobs.isEmpty) = true := by simpa
      rw [survivors,List.filter_cons,if_pos yes,List.map_cons,jobs_cons,jobs_cons]
      exact congrArg (f.jobs ++ ·) ih

theorem rent_survive (w : Nat → Nat) (xs : List Box) (t : Nat) :
    rent t (survivors w xs) ≤ rent t xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons f xs ih =>
    rw [survivors,List.filter_cons,rent_cons]
    split
    · rw [List.map_cons,rent_cons]
      exact Nat.add_le_add (Nat.le_refl _) ih
    · exact Nat.le_trans ih (Nat.le_add_left _ _)

theorem ids_survive {xs : List Box}
    (all : ∀ f ∈ xs, total (m.price t) f.ids = f.jobs.length) :
    ids (survivors (m.price t) xs) = (ids xs).filter (alive (m.price t)) := by
  induction xs with
  | nil => rfl
  | cons f xs ih =>
    obtain ⟨eq,left⟩ := List.forall_mem_cons.mp all
    rw [survivors,List.filter_cons,ids_cons,List.filter_append]
    specialize ih left
    split
    · rw [List.map_cons,ids_cons]
      exact congrArg ((f.ids.filter (alive (m.price t))) ++ ·) ih
    · rename_i no
      have empty : f.jobs = [] := by simpa using no
      have gone : f.ids.filter (alive (m.price t)) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro x hx
        obtain ⟨here,pos⟩ := List.mem_filter.mp hx
        have lim := total_mem (m.price t) here
        simp only [alive,decide_eq_true_eq] at pos
        rw [eq,empty,List.length_nil] at lim
        omega
      rw [gone,List.nil_append]
      exact ih

#print axioms after_cut
#print axioms selected
#print axioms ids_survive
end Ticket.Threshold.Prune
