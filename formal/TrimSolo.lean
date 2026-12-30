import TrimMeter
import Margin

/-! During the first nonempty query, there is a single file. Its initial
materialization is the only write; renewals do not change its identity. -/
namespace Ticket.Threshold.Changing
open Machine Machine.Raw

def alone (f : Box) : Pool := ⟨f,[],f.due,0⟩
def Solo (ps : List Pool) := ps=[] ∨ ∃ f, ps=[alone f]

variable {m : Model} {h : Log} {t a b : Nat} {ps : List Pool} {xs : IDs}

theorem one_replan (t : Nat) (f : Box) : replan t f [] [] = ⟨[alone f],[]⟩ := by
  simp [replan,site,captured,free,Site.fuel,Threshold.plan,pick,rank,order,Site.finish,alone]

theorem single_write (m : Model) (t : Nat) (f : IDs) :
    Path.charge m 1 t [f] [f]=1 := by
  have seen : Path.Seen f [f] := ⟨f,List.mem_cons_self,Path.Same.refl f⟩
  simp [Path.charge,Path.New,seen]

theorem solo_step (fit : OK m h t ps) (small : Solo ps) (shape : xs=[] ∨ ps=[])
    (positive : xs≠[] → 0<total (m.price t) xs) :
    let z := execute (m.price t) t xs ps
    Solo z.pools ∧
    rent t (fs z.pools) ≤ rent t (fs ps) + z.marks.length ∧
    Path.charge m 1 t (output (fs ps)) (output (fs z.pools)) ≤
      total (m.price t) xs + (fs z.pools).length := by
  by_cases none : xs=[]
  · subst xs
    rcases small with rfl|⟨f,rfl⟩
    · have id : execute (m.price t) t [] [] = ⟨[],[]⟩ :=
        Dilate.idle _ (by simp [Dilate.Quiet])
      simp [id,Solo,output,Path.charge,Path.New]
    by_cases due : f.due=t
    · let p := alone f
      have eq : execute (m.price t) t [] [alone f] =
          ⟨[alone (nextBox t p)],issue t p.cap p.root.jobs⟩ := by
        have wakeup : wake t [p]=dispatch t p [] := by
          simp [wake,order,show p.wake=t from due]
        change combine ⟨[p],[]⟩ (wake t [p]) = _
        rw [wakeup,dispatch,show p.rest=[] from rfl,one_replan]
        simp [combine,addMarks]
      simp only [eq]
      refine ⟨Or.inr ⟨_,rfl⟩,?_,?_⟩
      · simp [p,alone,nextBox,Pool.cap,due]; omega
      · exact Nat.le_of_eq (single_write m t f.ids)
    · have later := (fit _ List.mem_cons_self).wake
      change t ≤ f.due at later
      have quiet : Dilate.Quiet (t+1) [alone f] := by
        intro p hp
        obtain rfl := List.mem_singleton.mp hp
        change t+1 ≤ f.due
        omega
      simp only [Dilate.idle _ quiet]
      exact ⟨Or.inr ⟨f,rfl⟩,Nat.le_refl _,Nat.le_of_eq (single_write m t f.ids)⟩
  · have empty := shape.resolve_left none
    subst ps
    let f := bornBox (m.price t) t xs
    have cost : f.jobs.length = total (m.price t) xs := by simp [f,bornBox,freshTags,schedule_length]
    have delay : f.due=t+f.jobs.length := by simp [f,bornBox]
    have alive := positive none
    have quiet : Dilate.Quiet (t+1) [alone f] := by
      intro p hp
      obtain rfl := List.mem_singleton.mp hp
      change t+1 ≤ f.due
      omega
    have eq : execute (m.price t) t xs [] = ⟨[alone f],f.jobs⟩ := by
      have acceptEq : accept (m.price t) t xs []=⟨[alone f],f.jobs⟩ := by
        rw [accept,if_neg none]
        change addMarks f.jobs (replan t f [] [])=_
        rw [one_replan]
        simp [addMarks]
      rw [execute,acceptEq]
      change combine ⟨[alone f],f.jobs⟩ (wake t [alone f])=_
      rw [Dilate.idle_wake quiet]
      simp [combine,addMarks]
    simp only [eq]
    refine ⟨Or.inr ⟨f,rfl⟩,?_,?_⟩
    · simp only [fs_cons,alone,List.nil_append,fs_nil,rent_cons,rent_nil]
      omega
    · change Path.charge m 1 t [] [xs] ≤ _ + 1
      simp [Path.charge,Path.New,Path.Seen,Path.filePrice,total]

structure Window (m : Model) (a b : Nat) : Prop extends Saving.Window m a b where
  flat : ∀ t, a ≤ t → t+1 < b → m.price (t+1) = m.price t

theorem vacant (w : Window m a b) (st : Inv m t h ps) (early : t ≤ a) : ps=[] := by
  cases ps with
  | nil => rfl
  | cons p ps =>
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (st.fit _ List.mem_cons_self).root.not_empty
    have mem := tagged (ids_mem (boxes:=fs (p::ps)) (f:=p.root) List.mem_cons_self hx)
    rw [st.partition x] at mem
    have before : m.born x<t := by split at mem <;> omega
    have eq := w.only x (Nat.lt_trans before (Nat.lt_of_le_of_lt early w.nonempty))
    omega

theorem early_shape (w : Window m a b) (st : Inv m t h ps)
    (arr : Arrival m t xs) (early : t<b) :
    (xs=[] ∨ ps=[]) ∧ (t<a → xs=[] ∧ ps=[]) := by
  have starts : xs≠[] → t=a := by
    intro nonempty
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ nonempty
    have eq := arr.here hx
    exact eq.symm.trans (w.only _ (eq ▸ early))
  constructor
  · by_cases empty : xs=[]
    · exact Or.inl empty
    · exact Or.inr (vacant w st (Nat.le_of_eq (starts empty)))
  · intro lt
    exact ⟨Classical.byContradiction (fun no => Nat.ne_of_lt lt (starts no)),
      vacant w st (Nat.le_of_lt lt)⟩

theorem no_extra (small : Solo ps) : extras ps=0 := by
  rcases small with rfl|⟨f,rfl⟩ <;> rfl

#print axioms solo_step
#print axioms early_shape
end Ticket.Threshold.Changing
