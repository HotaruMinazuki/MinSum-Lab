import HeapLive

/-! A trace records the two input heaps of each controller meld.
An invocation with an empty operand compares no keys. A nonempty heap
carries one extra unit in addition to its number of outer files.
The traces below are for a separate audit and need not be retained. -/
namespace Ticket.Machine.Leftist.Trace
open Heap

abbrev Call := Heap × Heap
abbrev Log := List Call
def use (a b : Heap) : Log := [(a,b)]

def token : Heap → Nat
  | empty => 0
  | node _ _ _ _ => 1

def space (h : Heap) := size h + token h
def paid (c : Call) := token c.1 * token c.2
def tests (c : Call) := (join c.1 c.2).2

theorem live_test (a b : Heap) :
    paid (a,b) = if tests (a,b) = 0 then 0 else 1 := by
  cases a <;> cases b <;> simp only [paid,token,tests,join] <;>
    first | rfl | split <;> simp

theorem token_le (h : Heap) : token h ≤ 1 := by cases h <;> simp [token]

theorem token_size (h : Heap) : token h = if size h = 0 then 0 else 1 := by
  cases h <;> simp [token,size]

theorem charge_meld (a b : Heap) :
    paid (a,b) + space (meld a b) = space a + space b := by
  simp only [space,paid,token_size,meld_size]
  split <;> split <;> split <;> omega

theorem pop_credit (i : Nat) (x : Item) (l r : Heap) :
    space l + space r ≤ space (node i x l r) := by
  have := token_le l
  have := token_le r
  simp only [space,size,show token (node i x l r) = 1 by rfl]
  omega

structure Account (log : Log) (before after : Nat) : Prop where
  spent : total paid log + after ≤ before
  calls : ∀ e ∈ log, Valid e.1 ∧ Valid e.2 ∧ size e.1 + size e.2 ≤ before

theorem skip {a b : Nat} (h : b ≤ a) : Account [] a b :=
  ⟨by simpa using h,by intro e h; contradiction⟩

theorem keep (a : Nat) : Account [] a a := skip (Nat.le_refl a)

theorem Account.relax {log : Log} {a b c d : Nat} (h : Account log a b)
    (left : a ≤ c) (right : d ≤ b+(c-a)) : Account log c d := by
  refine ⟨by have := h.spent; omega,?_⟩
  intro e he
  obtain ⟨l,r,n⟩ := h.calls e he
  exact ⟨l,r,Nat.le_trans n left⟩

theorem Account.pad {log : Log} {a b : Nat} (h : Account log a b) (k : Nat) :
    Account log (a+k) (b+k) := h.relax (by omega) (by omega)

theorem Account.both {x y : Log} {a b c d : Nat} (f : Account x a b) (g : Account y c d) :
    Account (x++y) (a+c) (b+d) := by
  refine ⟨?_,?_⟩
  · rw [total_join]
    have := f.spent
    have := g.spent
    omega
  · intro e he
    rcases List.mem_append.mp he with hx|hy
    · obtain ⟨l,r,n⟩ := f.calls e hx
      exact ⟨l,r,by omega⟩
    · obtain ⟨l,r,n⟩ := g.calls e hy
      exact ⟨l,r,by omega⟩

theorem Account.thenDo {x y : Log} {a b c : Nat} (f : Account x a b) (g : Account y b c) :
    Account (x++y) a c := by
  have h := f.spent
  refine ⟨?_,?_⟩
  · rw [total_join]
    have := g.spent
    omega
  · intro e he
    rcases List.mem_append.mp he with hx|hy
    · exact f.calls e hx
    · obtain ⟨l,r,n⟩ := g.calls e hy
      exact ⟨l,r,by omega⟩

theorem single {a b : Heap} (left : Valid a) (right : Valid b) :
    Account (use a b) (space a + space b) (space (meld a b)) := by
  refine ⟨Nat.le_of_eq (charge_meld _ _),?_⟩
  intro e he
  obtain rfl := List.mem_singleton.mp he
  exact ⟨left,right,by simp only [space]; omega⟩

theorem log_mono {a b : Nat} (le : a ≤ b) : (a+1).log2 ≤ (b+1).log2 :=
  (Nat.le_log2 (Nat.succ_ne_zero b)).mpr
    (Nat.le_trans (Nat.log2_self_le (Nat.succ_ne_zero a)) (Nat.succ_le_succ le))

theorem Account.keys {log : Log} {a b : Nat} (h : Account log a b) :
    total tests log ≤ 2*(a+1).log2*total paid log := by
  have per : ∀ c ∈ log, tests c ≤ 2*(a+1).log2 * paid c := by
    rintro ⟨s,t⟩ found
    obtain ⟨l,r,bound⟩ := h.calls _ found
    change size s + size t ≤ a at bound
    rw [live_test]
    split
    · next zero => rw [zero,Nat.mul_zero]; exact Nat.le_refl 0
    · rw [Nat.mul_one]
      have small := comparisons (a:=s) (b:=t) l r
      have one := log_mono (show size s ≤ a by omega)
      have two := log_mono (show size t ≤ a by omega)
      change (join s t).2 ≤ _
      omega
  apply Nat.le_trans (total_mono per)
  clear per h
  induction log with
  | nil => simp
  | cons e rest ih =>
    rw [total_cons,total_cons,Nat.mul_add]
    exact Nat.add_le_add_left ih _

def draining : Heap → Log
  | empty => []
  | node _ _ l r => use l r ++ draining (meld l r)
termination_by h => size h
decreasing_by exact pop_small _ _ _ _

def releasing (t : Nat) : Heap → Log
  | empty => []
  | node _ x l r =>
    if x.file.due ≤ t then use l r ++ releasing t (meld l r) else []
termination_by h => size h
decreasing_by exact pop_small _ _ _ _

def packing : Heap → Nat → Log
  | empty,_ => []
  | node _ x l r,n =>
    if x.file.mass < n then use l r ++ packing (meld l r) (n-x.file.mass) else []
termination_by h _ => size h
decreasing_by exact pop_small _ _ _ _

theorem pop {i : Nat} {x : Item} {l r : Heap} (h : Valid (node i x l r)) :
    Account (use l r) (space (node i x l r)) (space (meld l r)) :=
  (single h.1 h.2.1).relax (pop_credit _ _ _ _) (Nat.le_add_right _ _)

theorem drain_bill {h : Heap} (ok : Valid h) : Account (draining h) (space h) 0 := by
  induction h using drain.induct with
  | case1 => rw [draining]; exact skip (Nat.zero_le _)
  | case2 i x l r ih =>
    rw [draining]
    exact (pop ok).thenDo (ih (meld_ok ok.1 ok.2.1))

theorem release_bill {h : Heap} (ok : Valid h) (t : Nat) :
    Account (releasing t h) (space h) (space (collectDue t h).2) := by
  induction h using drain.induct with
  | case1 => rw [releasing,collectDue]; exact keep _
  | case2 i x l r ih =>
    rw [releasing,collectDue]
    split
    · exact (pop ok).thenDo (ih (meld_ok ok.1 ok.2.1))
    · exact keep _

theorem packing_bill {h : Heap} (ok : Valid h) (n : Nat) :
    Account (packing h n) (space h) (space (consume h n).2) := by
  induction h using drain.induct generalizing n with
  | case1 => rw [packing,consume]; exact keep _
  | case2 i x l r ih =>
    rw [packing,consume]
    split
    · exact (pop ok).thenDo (ih (meld_ok ok.1 ok.2.1) _)
    · exact keep _

#print axioms live_test
#print axioms Account.keys
#print axioms drain_bill
#print axioms release_bill
#print axioms packing_bill
end Ticket.Machine.Leftist.Trace

