import StackLive

/-! Leftist heaps for the outer files. Nodes cache the minimum ID of
their file and the rank of the right spine. The cost component counts
comparisons of cached keys, not machine cycles or file weights. -/
namespace Ticket.Machine.Leftist

structure Item where
  file : Chunk
  smallest : Nat
  correct : smallest = lowID file
deriving Repr

def item (f : Chunk) : Item := ⟨f,lowID f,rfl⟩

def prior (x y : Item) :=
  decide (x.file.due < y.file.due ∨ (x.file.due = y.file.due ∧ x.smallest ≤ y.smallest))

theorem prior_eq (x y : Item) : prior x y = key x.file y.file := by
  simp only [prior,key,x.correct,y.correct]

def LE (x y : Chunk) := key x y = true

theorem transitive {x y z : Chunk} (a : LE x y) (b : LE y z) : LE x z := by
  simp only [LE,key,decide_eq_true_eq] at *
  omega

theorem reversed {x y : Item} (h : ¬ prior x y = true) : LE y.file x.file := by
  simp only [LE,prior_eq,key,decide_eq_true_eq] at *
  omega

inductive Heap where
  | empty
  | node (rank : Nat) (x : Item) (l r : Heap)
deriving Repr

open Heap

def rank : Heap → Nat
  | empty => 0
  | node d _ _ _ => d

def size : Heap → Nat
  | empty => 0
  | node _ _ l r => size l + size r + 1

def all : Heap → List Chunk
  | empty => []
  | node _ x l r => x.file::(all l ++ all r)

def Valid : Heap → Prop
  | empty => True
  | node d x l r => Valid l ∧ Valid r ∧ rank r ≤ rank l ∧ d = rank r+1 ∧
      ∀ f ∈ all l ++ all r, LE x.file f

def make (x : Item) (a b : Heap) : Heap :=
  if rank b ≤ rank a then node (rank b+1) x a b else node (rank a+1) x b a

theorem make_all (x : Item) (a b : Heap) :
    (all (make x a b)).Perm (x.file::(all a ++ all b)) := by
  rw [make]
  split
  · exact List.Perm.refl _
  · exact List.Perm.cons _ List.perm_append_comm

theorem make_valid (x : Item) {a b : Heap} (va : Valid a) (vb : Valid b)
    (lower : ∀ f ∈ all a ++ all b, LE x.file f) : Valid (make x a b) := by
  rw [make]
  split
  · next h => exact ⟨va,vb,h,rfl,lower⟩
  · next h =>
    refine ⟨vb,va,Nat.le_of_not_ge h,rfl,?_⟩
    intro f hf
    exact lower f (List.mem_append.mpr (List.mem_append.mp hf).symm)

def join : Heap → Heap → Heap × Nat
  | empty, b => (b,0)
  | a, empty => (a,0)
  | node i x l r,node j y u v =>
    if prior x y then
      let s := join r (node j y u v)
      (make x l s.1,1+s.2)
    else
      let s := join (node i x l r) v
      (make y u s.1,1+s.2)
termination_by a b => size a + size b
decreasing_by all_goals simp only [size]; omega

def meld (a b : Heap) := (join a b).1

theorem size_all (h : Heap) : (all h).length = size h := by
  induction h with
  | empty => rfl
  | node _ _ l r il ir => simp only [all,size,List.length_cons,List.length_append,il,ir]

theorem rank_size {h : Heap} (ok : Valid h) : 2 ^ rank h ≤ size h + 1 := by
  induction h with
  | empty => exact Nat.le_refl _
  | node d x l r il ir =>
    obtain ⟨left,right,less,rk,_⟩ := ok
    have low := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) less) (il left)
    have high := ir right
    rw [size,rank,rk,Nat.pow_succ]
    omega

theorem rank_log {h : Heap} (ok : Valid h) : rank h ≤ (size h+1).log2 :=
  (Nat.le_log2 (Nat.succ_ne_zero _)).mpr (rank_size ok)


theorem join_perm (a b : Heap) : (all (join a b).1).Perm (all a ++ all b) := by
  induction a,b using join.induct with
  | case1 b => rw [join,all,List.nil_append]
  | case2 a hn => rw [join,all,List.append_nil]; exact hn
  | case3 i x l r j y u v cmp ih =>
    rw [join,if_pos cmp]
    apply (make_all x _ _).trans
    rw [all,List.cons_append,List.append_assoc]
    exact List.Perm.cons _ (ih.append_left _)
  | case4 i x l r j y u v cmp ih =>
    rw [join,if_neg cmp]
    apply (make_all y _ _).trans
    apply List.Perm.trans _ List.perm_append_comm
    rw [all,List.cons_append,List.append_assoc]
    exact List.Perm.cons _ ((ih.trans List.perm_append_comm).append_left _)

theorem lower_all {i : Nat} {x : Item} {l r : Heap} (ok : Valid (node i x l r))
    {z : Chunk} (lo : LE z x.file) : ∀ f ∈ all (node i x l r), LE z f := by
  intro f h
  rcases List.mem_cons.mp h with rfl|tail
  · exact lo
  · exact transitive lo (ok.2.2.2.2 f tail)

theorem join_correct {a b : Heap} (left : Valid a) (right : Valid b) :
    Valid (join a b).1 ∧ (join a b).2 ≤ rank a + rank b := by
  induction a,b using join.induct with
  | case1 b => rw [join]; exact ⟨right,Nat.zero_le _⟩
  | case2 a hn => rw [join]; exact ⟨left,Nat.zero_le _⟩; exact hn
  | case3 i x l r j y u v cmp ih =>
    obtain ⟨valid,cost⟩ := ih left.2.1 right
    have low : LE x.file y.file := by rw [prior_eq] at cmp; exact cmp
    have rk := left.2.2.2.1
    rw [join,if_pos cmp]
    constructor
    · apply make_valid x left.1 valid
      intro f hf
      rcases List.mem_append.mp hf with hl|tail
      · exact left.2.2.2.2 _ (List.mem_append_left _ hl)
      rcases List.mem_append.mp ((join_perm _ _).mem_iff.mp tail) with hr|other
      · exact left.2.2.2.2 _ (List.mem_append_right _ hr)
      · exact lower_all right low _ other
    · simp only [rank] at cost rk ⊢
      omega
  | case4 i x l r j y u v cmp ih =>
    obtain ⟨valid,cost⟩ := ih left right.2.1
    have rk := right.2.2.2.1
    rw [join,if_neg cmp]
    constructor
    · apply make_valid y right.1 valid
      intro f hf
      rcases List.mem_append.mp hf with hl|tail
      · exact right.2.2.2.2 _ (List.mem_append_left _ hl)
      rcases List.mem_append.mp ((join_perm _ _).mem_iff.mp tail) with other|hr
      · exact lower_all left (reversed cmp) _ other
      · exact right.2.2.2.2 _ (List.mem_append_right _ hr)
    · simp only [rank] at cost rk ⊢
      omega

theorem comparisons {a b : Heap} (left : Valid a) (right : Valid b) :
    (join a b).2 ≤ (size a+1).log2 + (size b+1).log2 :=
  Nat.le_trans (join_correct left right).2 (Nat.add_le_add (rank_log left) (rank_log right))

theorem meld_ok {a b : Heap} (left : Valid a) (right : Valid b) : Valid (meld a b) :=
  (join_correct left right).1

theorem meld_perm (a b : Heap) : (all (meld a b)).Perm (all a ++ all b) := join_perm _ _

theorem meld_size (a b : Heap) : size (meld a b) = size a + size b := by
  rw [← size_all,(meld_perm a b).length_eq,List.length_append,size_all,size_all]

theorem pop_small (i : Nat) (x : Item) (l r : Heap) :
    size (meld l r) < size (node i x l r) := by rw [size,meld_size]; omega

#print axioms join_perm
#print axioms join_correct
#print axioms comparisons
end Ticket.Machine.Leftist

