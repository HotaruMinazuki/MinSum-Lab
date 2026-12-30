import TSChoose

/-! Pending all-zero batches have one separate physical file until the
    next tick issuing a positive service. Its head witnesses every new
    archive receipt. The latest head comes from the latest zero batch. -/
namespace Ticket.Threshold
open Machine

structure Store where
  pools : List Pool
  pending : IDs

def Store.parts (s : Store) :=
  if s.pending=[] then fs s.pools else ⟨s.pending,[],0⟩::fs s.pools

def Store.frame (s : Store) := output s.parts
def Store.bank (s : Store) (t : Nat) := phi t s.pools

def Witness (m : Model) (t : Nat) (h : Log) (xs : IDs) :=
  ∀ x ys, xs=x::ys → m.born x ≤ t ∧
    ∀ a ∈ h, t ≤ a.tick → a.issued < m.born x

def token (x t : Nat) : Mark := ⟨x,0,t,t,true⟩
def tokenList (t : Nat) : IDs → Log
 | [] => []
 | x::_ => [token x t]

structure Stable (m : Model) (t : Nat) (h : Log) (s : Store) : Prop where
  fit : OK m h t s.pools
  partition : ∀ x, (ids s.parts).count x = if m.born x < t then 1 else 0
  past : older m t h
  free : total (m.price t) s.pending=0
  good : Witness m t h s.pending

variable {m : Model} {h : Log} {t : Nat} {s : Store} {xs zs : IDs} {ps : List Pool}

@[simp] theorem Store.all (s : Store) : ids s.parts=s.pending++ids (fs s.pools) := by
  unfold Store.parts
  split
  · rename_i no
    rw [no,List.nil_append]
  · rfl

theorem Store.active (s : Store) : output (fs s.pools) ⊆ s.frame := by
  intro v hv
  unfold Store.frame Store.parts
  split
  · exact hv
  · exact List.mem_cons_of_mem _ hv

theorem Store.bill (s : Store) (prev : Path.Frame) (free : total (m.price t) s.pending=0) :
    Path.charge m 1 t prev s.frame ≤
      Threshold.bill (m.price t) prev (fs s.pools) + s.parts.length := by
  have eq : Path.filePrice m 1 t = total (m.price t) := by
    funext k
    simp [Path.filePrice,total]
  rw [Path.charge,eq,Nat.mul_one]
  change total (total (m.price t)) (Path.New prev (output s.parts)) + s.frame.length ≤ _
  rw [← actual_fee,show s.frame.length=s.parts.length by simp [Store.frame,output]]
  have zero : newFee (m.price t) prev s.pending=0 := by simp [newFee,free]
  unfold Store.parts
  split
  · exact Nat.le_refl _
  · rw [fee_cons,zero,Nat.zero_add]
    exact Nat.le_refl _

theorem Stable.start (m : Model) : Stable m 0 [] ⟨[],[]⟩ := by
  constructor <;> simp [OK,older,Witness]

theorem Stable.frame (st : Stable m (t+1) h s) : Path.FrameOK m 1 t s.frame := by
  have nd : ∀ x, (ids s.parts).count x ≤ 1 := by
    intro x
    rw [st.partition x]
    split <;> omega
  have real : ∀ f ∈ s.parts, f.ids ≠ [] := by
    have pos : ∀ f ∈ fs s.pools, f.ids ≠ [] := by
      intro f hf
      obtain ⟨_,_,_,ok⟩ := st.fit.boxes f hf
      exact ok.not_empty
    unfold Store.parts
    split
    · exact pos
    · exact List.forall_mem_cons.mpr ⟨by assumption,pos⟩
  obtain ⟨one,distinct⟩ := one_output real nd
  refine ⟨one,?_,?_⟩
  · intro ys hy
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hy
    refine ⟨distinct f hf,?_⟩
    intro x hx
    have present := tagged (ids_mem hf hx)
    rw [st.partition x] at present
    split at present <;> omega
  · intro x old
    have present : x ∈ ids s.parts := by
      rw [← List.count_pos_iff,st.partition x]
      split <;> omega
    obtain ⟨f,hf,hx⟩ := List.mem_flatMap.mp present
    exact ⟨f.ids,List.mem_map.mpr ⟨f,hf,rfl⟩,hx⟩

theorem Stable.counted (st : Stable m t h s) (input : Arrival m t xs) (x : Nat) :
    (xs++ids s.parts).count x=if m.born x < t+1 then 1 else 0 := by
  rw [List.count_append,input x,st.partition x]
  split <;> split <;> split <;> omega

theorem Witness.mark (archive : Witness m t h zs) (stop : t<m.horizon) :
    More m h (tokenList t zs) := by
  cases zs with
  | nil => exact More.nil _ _
  | cons x tail =>
    obtain ⟨born,clean⟩ := archive x tail rfl
    refine ⟨?_,?_⟩
    · simp [Group,tokenList,Eligible,token,born,stop]
    · intro a ha b hb
      obtain rfl := List.mem_singleton.mp hb
      refine ⟨by simp [token],?_⟩
      intro sync
      exact clean a ha (Nat.le_of_eq sync.symm)

theorem Witness.next (archive : Witness m t h zs) :
    Witness m (t+1) (h++tokenList t zs) zs := by
  intro x tail eq
  subst zs
  obtain ⟨born,clean⟩ := archive x tail rfl
  refine ⟨by omega,?_⟩
  intro a ha recent
  rcases List.mem_append.mp ha with old|just
  · exact clean a old (by omega)
  · obtain rfl := List.mem_singleton.mp just
    change t+1 ≤ t at recent
    omega

theorem OK.token (ok : OK m h t ps) (after : After t ps) (free : total (m.price t) zs=0) :
    OK m (h++tokenList t zs) t ps := by
  cases zs with
  | nil => simpa [tokenList] using ok
  | cons x tail =>
    have zero : m.price t x=0 := by rw [total_cons] at free; omega
    intro p hp
    have old := ok p hp
    refine ⟨old.wake,?_,old.funds⟩
    intro f hf
    have yes := old.all f hf
    refine ⟨yes.low,yes.upto,yes.positive,?_,yes.fits⟩
    refine ⟨yes.pure.tally,yes.pure.separate,yes.pure.member,?_,?_⟩
    · intro a ha b hb eq
      rcases List.mem_append.mp hb with prior|new
      · exact yes.pure.earlier _ ha _ prior eq
      · obtain rfl := List.mem_singleton.mp new
        have id : x=a.x := congrArg Prod.fst eq
        have high := (yes.pure.member _ ha).2.1
        rw [← id,zero] at high
        omega
    · intro a ha b hb born
      rcases List.mem_append.mp hb with prior|new
      · exact yes.pure.guard _ ha _ prior born
      · obtain rfl := List.mem_singleton.mp new
        exact Nat.lt_of_lt_of_le (after p hp) old.window.2

theorem older.extend {z : Log} (past : older m t h) (good : More m h z)
    (time : ∀ a ∈ z, a.issued=t) : older m (t+1) (h++z) := by
  intro a ha
  rcases List.mem_append.mp ha with old|new
  · obtain ⟨age,prior⟩ := past a old
    exact ⟨age,by omega⟩
  · exact ⟨(good.valid.1 _ new).1,by rw [time _ new]; omega⟩

#print axioms Stable.frame
#print axioms Witness.mark
#print axioms Witness.next
#print axioms OK.token
end Ticket.Threshold
