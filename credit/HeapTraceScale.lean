import HeapTraceLive

/-! Rescaling the heap-backed controller. Only actual grid changes
traverse the stack. Each such change at least doubles its denominator.
An outer node is visited by growHeap. A stack cell is read by map and
then rebuilt by prepend. Empty children and list terminators are counted. -/
namespace Ticket.Machine.Leftist.Trace
open Raw.Fractional

def change (s : Deck) (a b : Nat) : List Deck := if b/a = 1 then [] else [s]

def scales (p : Tape) (i : Nat) (c : Controller) : List IDs → List Deck
  | [] => []
  | fresh::xs =>
    let r := next c i fresh (p i)
    change c.stack c.grid r.grid ++ scales p (i+1) r xs

def history (xs : List IDs) (p : Tape) := scales p 0 start xs

theorem log_step {a b : Nat} (pos : 0 < a) (endpos : 0 < b) (dvd : a ∣ b) (s : Deck) :
    (change s a b).length + a.log2 ≤ b.log2 := by
  apply (Nat.le_log2 (Nat.ne_of_gt endpos)).mpr
  have old := Nat.log2_self_le (Nat.ne_of_gt pos)
  have eq := Nat.mul_div_cancel' dvd
  rw [change]
  split
  · rw [List.length_nil,Nat.zero_add]
    exact Nat.le_trans old (Nat.le_of_dvd endpos dvd)
  · next many =>
    have hp : 0 < b/a := Nat.pos_of_ne_zero
      (Nat.ne_zero_of_mul_ne_zero_right (by rw [eq]; exact Nat.ne_of_gt endpos))
    have scale : 2 ≤ b/a := by omega
    rw [List.length_cons,List.length_nil,Nat.add_comm,Nat.pow_succ]
    exact Nat.le_trans (Nat.mul_le_mul old scale) (Nat.le_of_eq eq)

theorem scale_steps {c : Controller} (ok : ReadyState c) (p : Tape) (i : Nat) (xs : List IDs) :
    (scales p i c xs).length + c.grid.log2 ≤ (finish p i c xs).grid.log2 ∧
    ∀ s ∈ scales p i c xs, credit s ≤ credit c.stack + 2*total ticket xs := by
  induction xs generalizing i c with
  | nil => simp [scales,finish]
  | cons fresh xs ih =>
    let r := next c i fresh (p i)
    obtain ⟨first,ready⟩ := round_bill ok i fresh (p i)
    have cost : credit r.stack ≤ credit c.stack + 2*ticket fresh :=
      Nat.le_trans (Nat.le_add_left _ _) first.spent
    have unit := log_step ok.pos ready.pos (Nat.dvd_lcm_left _ _) c.stack
    obtain ⟨count,cap⟩ := ih ready (i+1)
    rw [scales,finish,List.length_append,total_cons,Nat.mul_add]
    constructor
    · omega
    · intro s hs
      rcases List.mem_append.mp hs with head|rest
      · rw [change] at head
        split at head
        · contradiction
        · obtain rfl := List.mem_singleton.mp head
          omega
      · have tail := cap s rest
        unfold r at cost
        omega

theorem final_grid {c : Controller} {xs rem : List IDs} {p : Tape} {i : Nat}
    (seen : c.seen = (xs.take i).flatten) (grid : c.grid = resolution (xs.take i) p)
    (tail : xs.drop i = rem) : (finish p i c rem).grid = resolution xs p := by
  induction rem generalizing i c with
  | nil =>
    have small := congrArg List.length tail
    rw [List.length_drop,List.length_nil] at small
    rw [finish,grid,List.take_of_length_le (by omega)]
  | cons fresh rem ih =>
    have len := congrArg List.length tail
    rw [List.length_drop,List.length_cons] at len
    have inside : i < xs.length := by omega
    rw [List.drop_eq_getElem_cons inside] at tail
    obtain ⟨head,later⟩ := List.cons.inj tail
    have row : fresh = Raw.get xs i := by simp [Raw.get,inside,head]
    have ids : c.seen ++ fresh = Raw.arrived xs i := by rw [seen,row,arrived_step inside]
    rw [finish]
    apply ih ids _ later
    rw [resolution_step inside]
    change Nat.lcm c.grid (common ((c.seen ++ fresh).map (p i))) = _
    rw [grid,ids]

theorem resizing (xs : List IDs) (p : Tape) :
    (history xs p).length ≤ (resolution xs p).log2 ∧
    ∀ s ∈ history xs p, credit s ≤ 2*total ticket xs := by
  have base : ReadyState start := ⟨Nat.zero_lt_one,by intro x h; contradiction⟩
  obtain ⟨count,cap⟩ := scale_steps base p 0 xs
  have grid : (finish p 0 start xs).grid = resolution xs p :=
    final_grid (by simp [start]) (by simp [start,resolution,observations,common]) List.drop_zero
  rw [grid] at count
  rw [show credit start.stack = 0 from rfl,Nat.zero_add] at cap
  exact ⟨Nat.le_trans (Nat.le_add_right _ _) count,cap⟩

def copies (s : Deck) := total (fun h : Cell => 1 + size h.pool.rest) s

def treeVisits : Heap → Nat
  | Heap.empty => 1
  | Heap.node _ _ l r => 1 + treeVisits l + treeVisits r

def visits (s : Deck) :=
  2*(s.length+1) + total (fun h : Cell => treeVisits h.pool.rest) s

theorem tree_work (h : Heap) : treeVisits h = 2*size h + 1 := by
  induction h with
  | empty => rfl
  | node _ _ l r il ir => rw [treeVisits,size,il,ir]; omega

theorem scale_work (s : Deck) : copies s ≤ credit s ∧ visits s ≤ 2*credit s + 2 := by
  induction s with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons h s ih =>
    simp only [credit,copies,visits,total_cons,List.length_cons,fund,tree_work,space] at ih ⊢
    omega

theorem total_cap {α : Type} {f : α → Nat} {xs : List α} {limit : Nat}
    (cap : ∀ x ∈ xs, f x ≤ limit) : total f xs ≤ limit * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp cap
    rw [total_cons,List.length_cons,Nat.mul_succ,Nat.add_comm _ limit]
    exact Nat.add_le_add head (ih tail)

theorem scale_bound (xs : List IDs) (p : Tape) :
    let m := total ticket xs
    let b := (resolution xs p).log2
    (history xs p).length ≤ b ∧ total copies (history xs p) ≤ 2*m*b ∧
      total visits (history xs p) ≤ (4*m+2)*b := by
  obtain ⟨n,cap⟩ := resizing xs p
  refine ⟨n,Nat.le_trans (total_cap ?_) (Nat.mul_le_mul_left _ n),
    Nat.le_trans (total_cap ?_) (Nat.mul_le_mul_left _ n)⟩
  · intro s hs
    exact Nat.le_trans (scale_work s).1 (cap s hs)
  · intro s hs
    have := cap s hs
    have := (scale_work s).2
    omega

#print axioms final_grid
#print axioms resizing
#print axioms scale_work
#print axioms scale_bound
end Ticket.Machine.Leftist.Trace

