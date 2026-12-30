import TSPack

namespace Ticket.Threshold
open Machine

variable {m : Model} {h : Log} {t l : Nat} {a : Site}

theorem ReadySite.solo (ok : ReadySite m h t l a) (out : Away a t)
    (f : Nat) (empty : a.locked=[]) (no : a.todo=[]) :
    Solved m h t a (a.finish t f) := by
  let p : Pool := ⟨a.base,[],a.base.due,0⟩
  have eq : a.finish t f = ⟨p::a.outer,[]⟩ := by simp [Site.finish,empty,p]
  have root : PoolOK m h t p := by
    refine ⟨Nat.le_of_lt ok.future,?_,?_⟩
    · intro g hg
      obtain rfl := List.mem_singleton.mp hg
      exact ⟨Nat.le_refl _,Nat.le_refl _,ok.core.positive,ok.core.pure,ok.core.fits⟩
    · simp [p,Pool.cap]
  rw [eq]
  constructor
  · exact List.forall_mem_cons.mpr ⟨root,ok.idle⟩
  · intro prior
    exact List.forall_mem_cons.mpr ⟨ok.future,prior⟩
  · exact List.forall_mem_cons.mpr ⟨Nat.le_refl _,fun r hr =>
      Nat.le_trans (a.floor t) (Nat.le_of_lt (out r hr))⟩
  · exact More.nil _ _
  · simp
  · simp only [List.append_nil,fs_cons,jobs_cons,p,List.nil_append]
    exact fun _ mem => List.mem_append_left _ mem
  · simp [p,Site.stock,empty,no]
  · simp [p,Site.stock,empty,no]
  · intro pay _
    simp [Site.stock,p,Site.cash,phi,empty,no]

theorem ReadySite.complete (ok : ReadySite m h t l a) (out : Away a t)
    {f : Nat} (busy : a.locked ≠ []) (later : t<f) (start : l ≤ f)
    (early : f ≤ a.base.due) (cross : a.base.due ≤ f+rent t a.locked)
    (laterBox : ∀ b ∈ a.todo, f ≤ b.due)
    (laterPool : ∀ p ∈ a.outer, f ≤ p.wake)
    (fit : Room t a.base.due (jobs a.locked)) :
    Solved m h t a (a.finish t f) := by
  let p : Pool := ⟨a.made t,a.base::a.todo,f,a.certain t⟩
  have eq : a.finish t f = ⟨p::a.outer,a.issued t⟩ := by simp [Site.finish,busy,p]
  have fresh : PoolOK m h t p := by
    refine ⟨Nat.le_of_lt later,?_,ok.later_funds start early cross⟩
    refine List.forall_mem_cons.mpr ⟨ok.made_ok busy fit early,?_⟩
    refine List.forall_mem_cons.mpr ⟨?_,?_⟩
    · exact ⟨early,a.floor t,ok.core.positive,ok.core.pure.weaken (a.floor t),ok.core.fits⟩
    · intro b hb
      have valid := ok.todo b hb
      exact ⟨laterBox b hb,valid.upto,valid.positive,valid.pure,valid.fits⟩
  have caps : ∀ r ∈ p::a.outer, a.E t ≤ r.cap :=
    List.forall_mem_cons.mpr ⟨Nat.le_refl _,fun r hr => Nat.le_of_lt (out r hr)⟩
  rw [eq]
  constructor
  · exact List.forall_mem_cons.mpr ⟨fresh,ok.idle⟩
  · intro _
    exact List.forall_mem_cons.mpr ⟨later,fun q hq => Nat.lt_of_lt_of_le later (laterPool q hq)⟩
  · exact fun r hr => Nat.le_trans (a.floor t) (caps _ hr)
  · exact ok.issue_good
  · intro b hb
    obtain ⟨issued,delay,hi⟩ := ok.issue_inside hb
    exact ⟨issued,delay,fun r hr => Nat.lt_of_lt_of_le hi (caps _ hr)⟩
  · intro b hb
    change b ∈ jobs (a.made t::(a.base::a.todo)++fs a.outer)
    simp only [jobs_cons,List.cons_append,List.mem_append]
    rcases List.mem_append.mp hb with root|fresh
    · exact Or.inr (Or.inl root)
    · exact Or.inl (List.mem_append_left _ fresh)
  · apply List.perm_iff_count.mpr
    intro key
    simp only [fs_cons,Site.stock,ids_cons,ids_add,p,Site.made,List.count_append]
    omega
  · obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ busy
    have pos := List.length_pos_of_mem hx
    simp only [Site.stock,fs_cons,List.length_append,List.length_cons,p]
    omega
  · intro pay small
    have invoice := ok.pack_fee pay small
    have due : (a.made t).due = a.E t := rfl
    simp only [Site.cash,Site.stock,fs_cons,phi,fee_cons,fee_add,rent_add,rent_cons,
      extras_cons,p,due]
    omega

theorem ReadySite.attach (ok : ReadySite m h t l a) (out : Away a t)
    {p : Pool} {ps : List Pool} (perm : a.outer.Perm (p::ps))
    (early : p.wake+rent t a.locked ≤ a.base.due)
    (before : ∀ b ∈ a.todo, p.wake ≤ b.due) :
    Solved m h t a (a.attach t p ps) := by
  let r : Pool := {p with rest := p.rest ++ (a.base :: (a.boxes t ++ a.todo))}
  have seen : p ∈ a.outer := perm.mem_iff.mpr List.mem_cons_self
  have sub : ps ⊆ a.outer := fun _ hx => perm.mem_iff.mpr (List.mem_cons_of_mem _ hx)
  have old := ok.idle p seen
  have bound : p.wake ≤ a.base.due := by omega
  have big := Nat.le_of_lt (out _ seen)
  have full := Nat.le_trans (a.floor t) big
  have prior : PoolOK m h t r := by
    refine ⟨old.wake,?_,old.funds⟩
    intro b hb
    change b ∈ p.root::(p.rest++(a.base::(a.boxes t ++ a.todo))) at hb
    rw [← List.cons_append] at hb
    rcases List.mem_append.mp hb with kept|added
    · exact old.all b kept
    rcases List.mem_cons.mp added with eq|tail
    · subst b
      exact ⟨bound,full,ok.core.positive,ok.core.pure.weaken full,ok.core.fits⟩
    rcases List.mem_append.mp tail with made|later
    · exact ok.boxes_good (ok.low_room (ok.floor _ seen) early) _ _ bound big b made
    · have valid := ok.todo b later
      exact ⟨before b later,Nat.le_trans valid.upto big,valid.positive,
        valid.pure.weaken big,valid.fits⟩
  have caps : ∀ v ∈ r::ps, a.E t ≤ v.cap :=
    List.forall_mem_cons.mpr ⟨big,fun y hy => Nat.le_of_lt (out y (sub hy))⟩
  have st := stats_perm (perm.flatMap_right Pool.files) t
  have eq : extras a.outer=extras (p::ps) := total_perm _ perm
  change Solved m h t a ⟨r::ps,a.issued t⟩
  constructor
  · exact List.forall_mem_cons.mpr ⟨prior,fun y hy => ok.idle y (sub hy)⟩
  · intro was
    exact List.forall_mem_cons.mpr ⟨was p seen,fun y hy => was _ (sub hy)⟩
  · exact fun g hg => Nat.le_trans (a.floor t) (caps _ hg)
  · exact ok.issue_good
  · intro b hb
    obtain ⟨issued,delay,hi⟩ := ok.issue_inside hb
    exact ⟨issued,delay,fun g hg => Nat.lt_of_lt_of_le hi (caps _ hg)⟩
  · intro b hb
    simp only [fs_cons,r,jobs_cons,jobs_add,List.mem_append]
    rcases List.mem_append.mp hb with main|here
    · exact Or.inr (Or.inl (Or.inr (Or.inl main)))
    · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (a.boxes_keep _ here)))))
  · have rearrange : (ids (fs a.outer)).Perm (ids (fs (p::ps))) := st.1
    apply List.perm_iff_count.mpr
    intro key
    have same := List.perm_iff_count.mp rearrange key
    simp only [fs_cons,Site.stock,ids_add,ids_cons,r,Site.boxes_ids,List.count_append] at same ⊢
    omega
  · have same : (fs a.outer).length=(fs (p::ps)).length := st.2.1
    have compact := a.boxes_count t
    simp only [Site.stock,fs_cons,r,List.length_append,List.length_cons] at same ⊢
    omega
  · intro pay small
    have cost := ok.boxes_fee pay small
    have fEq : fee pay (fs a.outer)=fee pay (fs (p::ps)) := st.2.2.2.2 pay
    have rEq : rent t (fs a.outer)=rent t (fs (p::ps)) := st.2.2.2.1
    simp only [Site.cash,Site.stock,fs_cons,phi,fee_cons,fee_add,rent_add,rent_cons,
      extras_cons,r] at fEq rEq eq ⊢
    omega

#print axioms ReadySite.solo
#print axioms ReadySite.complete
#print axioms ReadySite.attach
end Ticket.Threshold
