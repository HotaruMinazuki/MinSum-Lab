import HeapJump

namespace Ticket.Machine.Leftist
open Scale Heap

def growItem (k : Nat) (x : Item) : Item := ⟨chunk k x.file,x.smallest,x.correct⟩

def growHeap (k : Nat) : Heap → Heap
  | empty => empty
  | node d x l r => node d (growItem k x) (growHeap k l) (growHeap k r)

theorem same_rank (k : Nat) (h : Heap) : rank (growHeap k h) = rank h := by cases h <;> rfl

theorem grow_make (k : Nat) (x : Item) (a b : Heap) :
    growHeap k (make x a b) = make (growItem k x) (growHeap k a) (growHeap k b) := by
  rw [make,make,same_rank,same_rank]
  split <;> rfl

theorem grow_all (k : Nat) (h : Heap) :
    all (growHeap k h) = (all h).map (chunk k) := by
  induction h with
  | empty => rfl
  | node d x l r il ir =>
    rw [growHeap,all,il,ir,all,List.map_cons,List.map_append]
    rfl

theorem grow_ok {k : Nat} (pos : 0 < k) {h : Heap} (ok : Valid h) :
    Valid (growHeap k h) := by
  induction h with
  | empty => exact True.intro
  | node d x l r il ir =>
    obtain ⟨left,right,small,rk,sorted⟩ := ok
    rw [growHeap,Valid,same_rank,same_rank]
    refine ⟨il left,ir right,small,rk,?_⟩
    rw [grow_all,grow_all,← List.map_append]
    intro f hf
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
    change key (chunk k x.file) (chunk k g) = true
    rw [key_scale pos]
    exact sorted g hg

theorem prior_scaled {k : Nat} (pos : 0 < k) (x y : Item) :
    prior (growItem k x) (growItem k y) = prior x y := by
  rw [prior_eq,prior_eq]
  exact key_scale pos _ _

theorem grow_meld {k : Nat} (pos : 0 < k) (a b : Heap) :
    growHeap k (meld a b) = meld (growHeap k a) (growHeap k b) := by
  induction a,b using join.induct with
  | case1 b => rw [meld,join,growHeap,meld,join]
  | case2 a ne =>
    have nonempty : growHeap k a ≠ empty := by cases a <;> simp_all [growHeap]
    rw [meld,join,growHeap,meld,join]
    all_goals assumption
  | case3 i x l r j y u v cmp ih =>
    rw [meld,join,if_pos cmp,growHeap,growHeap,
      meld,join,prior_scaled pos,if_pos cmp]
    dsimp only
    rw [grow_make]
    exact congrArg (make (growItem k x) (growHeap k l)) ih
  | case4 i x l r j y u v cmp ih =>
    rw [meld,join,if_neg cmp,growHeap,growHeap,
      meld,join,prior_scaled pos,if_neg cmp]
    dsimp only
    rw [grow_make]
    exact congrArg (make (growItem k y) (growHeap k u)) ih

theorem grow_drain {k : Nat} (pos : 0 < k) (h : Heap) :
    drain (growHeap k h) = (drain h).map (chunk k) := by
  induction h using drain.induct with
  | case1 => rw [growHeap,drain,List.map_nil]
  | case2 i x l r ih =>
    rw [growHeap,drain,← grow_meld pos,ih,drain,List.map_cons]
    rfl

def growPool (k : Nat) (b : Pool) : Pool :=
  ⟨chunk k b.root,chunk k b.pre,growHeap k b.rest⟩

theorem grow_bank {k : Nat} (pos : 0 < k) (b : Pool) :
    (growPool k b).bank = bank k b.bank := by
  simp only [growPool,Pool.bank,bank,grow_drain pos]

def regrid (k : Nat) (s : Deck) : Deck :=
  if k = 1 then s else prepend (s.map (fun e => growPool k e.pool)) []

theorem regrid_eq {k : Nat} (pos : 0 < k) {s : Deck} (ok : Safe s) :
    Safe (regrid k s) ∧ erase (regrid k s) = Stack.regrid k (erase s) := by
  by_cases one : k = 1
  · rw [one,regrid,if_pos rfl,Stack.regrid_same]
    exact ⟨ok,rfl⟩
  · have valid : PoolsValid (s.map (fun e => growPool k e.pool)) := by
      intro b hb
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
      exact grow_ok pos (ok a ha)
    rw [regrid,Stack.regrid,if_neg one,if_neg one]
    refine ⟨prepend_safe valid (by intro b hb; contradiction),?_⟩
    rw [prepend_eq valid,Stack.fromList]
    simp [erase,Stack.unpack,Cell.erase,Function.comp_def,grow_bank pos]

theorem regrid_valid {k t : Nat} {s : Deck} (pos : 0 < k) (ok : Well t s) :
    Well (t*k) (regrid k s) := by
  obtain ⟨safe,eq⟩ := regrid_eq pos ok.valid
  refine ⟨safe,?_,?_⟩
  · rw [eq]
    exact Stack.regrid_ok _ ok.cache
  · rw [banks,eq,Stack.regrid_eq]
    exact Stack.scale_order ok.order pos

theorem regrid_holds {u : IDs} {k : Nat} {s : Deck} (pos : 0 < k) (ok : Safe s)
    (prev : Holds u (banks s)) : Holds u (banks (regrid k s)) := by
  rw [banks,(regrid_eq pos ok).2,Stack.regrid_eq]
  exact scaled_holds prev k

#print axioms grow_meld
#print axioms grow_drain
#print axioms regrid_eq
end Ticket.Machine.Leftist

