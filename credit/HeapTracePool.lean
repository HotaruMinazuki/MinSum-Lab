import HeapTrace

namespace Ticket.Machine.Leftist.Trace
open Heap

def fund (b : Pool) := space b.rest + 2

def required (b : Batch) := if b.out = [] ∧ b.held = [] ∧ b.carry = 0 then 0 else 2

def reserve (b : Batch) := space b.pool + total fund b.idle + required b

theorem required_cap (b : Batch) : required b ≤ 2 := by unfold required; split <;> omega

theorem required_plus (a b : Batch) : required (a.plus b) ≤ required a + required b := by
  by_cases left : a.out = [] ∧ a.held = [] ∧ a.carry = 0
  · by_cases right : b.out = [] ∧ b.held = [] ∧ b.carry = 0
    · simp [required,Batch.plus,left,right]
    · have := required_cap (a.plus b)
      rw [show required b = 2 from if_neg right]
      omega
  · have := required_cap (a.plus b)
    rw [show required a = 2 from if_neg left]
    omega

def singleton (x : Chunk) := node 1 (item x) empty empty

def fusing : List Pool → Log
  | [] => []
  | b::ps =>
    (use (singleton b.main) b.rest ++ fusing ps) ++ use (insert b.main b.rest) (fuse ps)

theorem insert_bill (x : Chunk) {h : Heap} (ok : Valid h) :
    Account (use (singleton x) h) (space h + 2) (space (insert x h)) := by
  rw [Nat.add_comm]
  exact single (a:=singleton x) (by simp [singleton,Valid,rank,all]) ok

theorem fuse_bill {ps : List Pool} (ok : PoolsValid ps) :
    Account (fusing ps) (total fund ps) (space (fuse ps)) := by
  induction ps with
  | nil => exact keep 0
  | cons b ps ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ok
    exact ((insert_bill b.main head).both (ih tail)).thenDo
      (single (insert_ok b.main head) (fuse_ok tail))

def waking (t : Nat) (b : Pool) :=
  if b.root.due ≤ t then draining b.rest else releasing t b.rest

theorem wake_bill {b : Pool} (ok : Valid b.rest) (t : Nat) :
    Account (waking t b) (fund b) (reserve (wake t b)) := by
  have cap := required_cap (wake t b)
  rw [waking]
  by_cases due : b.root.due ≤ t
  · rw [if_pos due]
    apply (drain_bill ok).relax
    · unfold fund; omega
    · unfold reserve fund
      have pool : space (wake t b).pool = 0 := by rw [wake,if_pos due]; rfl
      have idle : (wake t b).idle = [] := by rw [wake,if_pos due]
      rw [pool,idle,total_nil]
      omega
  · rw [if_neg due]
    by_cases none : (collectDue t b.rest).1 = []
    · have off : releasing t b.rest = [] := by
        cases h : b.rest with
        | empty => rw [releasing]
        | node i f l r =>
          rw [h,collectDue] at none
          rw [releasing]
          split at none
          · contradiction
          · next no => rw [if_neg no]
      rw [off,wake,if_neg due,if_pos none]
      apply skip
      simp [reserve,space,token,size,required]
    · apply (release_bill ok t).relax
      · unfold fund; omega
      · unfold reserve fund
        have pool : (wake t b).pool = (collectDue t b.rest).2 := by
          rw [wake,if_neg due,if_neg none]
        have idle : (wake t b).idle = [] := by rw [wake,if_neg due,if_neg none]
        rw [pool,idle,total_nil]
        omega

theorem plus_bill {a b : Batch} (left : Valid a.pool) (right : Valid b.pool) :
    Account (use a.pool b.pool) (reserve a+reserve b) (reserve (a.plus b)) := by
  apply (single left right).relax
  · unfold reserve; omega
  · have cap := required_plus a b
    change reserve (a.plus b) ≤ _
    unfold reserve
    rw [show (a.plus b).pool = meld a.pool b.pool from rfl,
      show (a.plus b).idle = a.idle ++ b.idle from rfl,total_join]
    omega

def gathering (t : Nat) (fresh : IDs) : List Pool → Log
  | [] => []
  | b::ps => (waking t b ++ gathering t fresh ps) ++
      use (wake t b).pool (gather t fresh ps).pool

theorem gather_bill {ps : List Pool} (ok : PoolsValid ps) (t : Nat) (fresh : IDs) :
    Account (gathering t fresh ps) (total fund ps + 2*ticket fresh) (reserve (gather t fresh ps)) := by
  induction ps with
  | nil =>
    apply skip
    by_cases eq : fresh = [] <;> simp [gather,reserve,required,space,token,size,ticket,eq]
  | cons b ps ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ok
    rw [total_cons,Nat.add_assoc]
    exact ((wake_bill head t).both (ih tail)).thenDo
      (plus_bill (wake_eq t head).heap (gather_eq t fresh tail).heap)

def emitting (b : Batch) (p : Nat → Nat) (t : Nat) :=
  let r := b.economic.root p t
  if r.mass = 0 then []
  else (fusing b.idle ++ use b.pool (fuse b.idle)) ++
    packing (meld b.pool (fuse b.idle)) r.mass

theorem required_root {b : Batch} {p : Nat → Nat} {t : Nat}
    (used : (b.economic.root p t).mass ≠ 0 ∨ (b.economic.root p t).xs ≠ []) :
    required b = 2 := by
  rw [required]
  apply if_neg
  rintro ⟨out,held,carry⟩
  simp [Batch.economic,Harvest.root,Harvest.limit,Harvest.weight,out,held,carry] at used

theorem emit_bill {b : Batch} (pool : Valid b.pool) (idle : PoolsValid b.idle)
    (p : Nat → Nat) (t : Nat) :
    Account (emitting b p t) (reserve b) (total fund (emit b p t)) := by
  let r := b.economic.root p t
  rw [emitting,emit]
  by_cases free : r.mass = 0
  · simp only [show (b.economic.root p t).mass = 0 from free,if_pos]
    split
    · exact skip (Nat.zero_le _)
    · next nonempty =>
      have paid := required_root (p:=p) (t:=t) (b:=b) (Or.inr nonempty)
      apply skip
      simp only [reserve,paid,total_cons,total_nil,fund,space,token,size]
      omega
  · have paid := required_root (p:=p) (t:=t) (b:=b) (Or.inl free)
    have f := (fuse_bill idle).pad (space b.pool)
    rw [Nat.add_comm _ (space b.pool),Nat.add_comm (space (fuse b.idle))] at f
    have joined := f.thenDo (single pool (fuse_ok idle))
    have work := joined.thenDo (packing_bill (meld_ok pool (fuse_ok idle)) r.mass)
    simp only [if_neg (show (b.economic.root p t).mass ≠ 0 from free),
      reserve,paid,total_cons,total_nil,fund,Nat.add_zero]
    exact work.pad 2

#print axioms fuse_bill
#print axioms wake_bill
#print axioms gather_bill
#print axioms emit_bill
end Ticket.Machine.Leftist.Trace

