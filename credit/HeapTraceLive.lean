import HeapTraceStack

/-! The nonempty meld count and the number of comparisons depend only on
the number of nonempty input batches. The observation pass, output walk,
rescaling and all other arithmetic are outside this particular count. -/
namespace Ticket.Machine.Leftist.Trace
open Raw.Fractional

theorem grow_space (k : Nat) (h : Heap) : space (growHeap k h) = space h := by
  have equality : size (growHeap k h) = size h := by
    rw [← size_all,grow_all,List.length_map,size_all]
  rw [space,space,token_size,token_size,equality]

theorem regrid_credit (k : Nat) (s : Deck) : credit (regrid k s) = credit s := by
  rw [regrid]
  split
  · rfl
  · rw [prepend_credit]
    simp only [credit,total,List.map_map,Function.comp_def,fund,growPool,grow_space,
      List.map_nil,List.sum_nil,Nat.add_zero]

def round (c : Controller) (i : Nat) (fresh : IDs) (fees : Nat → Fee) : Log :=
  let d := Nat.lcm c.grid (common ((c.seen ++ fresh).map fees))
  segment (fun x => (fees x).units d) (i*d) fresh (regrid (d/c.grid) c.stack) d

structure ReadyState (c : Controller) : Prop where
  pos : 0 < c.grid
  safe : Safe c.stack

theorem round_bill {c : Controller} (ok : ReadyState c) (i : Nat)
    (fresh : IDs) (fees : Nat → Fee) :
    Account (round c i fresh fees) (credit c.stack + 2*ticket fresh)
      (credit (next c i fresh fees).stack) ∧ ReadyState (next c i fresh fees) := by
  let d := Nat.lcm c.grid (common ((c.seen ++ fresh).map fees))
  have pos : 0 < d := Nat.pos_of_ne_zero
    (Nat.lcm_ne_zero (Nat.ne_of_gt ok.pos) (Nat.ne_of_gt (common_pos _)))
  have eq : c.grid*(d/c.grid) = d := Nat.mul_div_cancel' (Nat.dvd_lcm_left _ _)
  have kpos : 0 < d/c.grid := Nat.pos_of_ne_zero
    (Nat.ne_zero_of_mul_ne_zero_right (by rw [eq]; exact Nat.ne_of_gt pos))
  obtain ⟨work,valid⟩ := block_bill (regrid_eq kpos ok.safe).1 (i*d) fresh
    (fun x => (fees x).units d) d
  rw [regrid_credit] at work
  exact ⟨work,pos,valid⟩

def audit (p : Tape) (i : Nat) (c : Controller) : List IDs → Log
  | [] => []
  | fresh::xs => round c i fresh (p i) ++ audit p (i+1) (next c i fresh (p i)) xs

def finish (p : Tape) (i : Nat) (c : Controller) : List IDs → Controller
  | [] => c
  | fresh::xs => finish p (i+1) (next c i fresh (p i)) xs

theorem audit_bill {c : Controller} (ok : ReadyState c) (p : Tape) (i : Nat) (xs : List IDs) :
    Account (audit p i c xs) (credit c.stack + 2*total ticket xs)
      (credit (finish p i c xs).stack) ∧ ReadyState (finish p i c xs) := by
  induction xs generalizing i c with
  | nil => exact ⟨keep _,ok⟩
  | cons fresh xs ih =>
    obtain ⟨first,safe⟩ := round_bill ok i fresh (p i)
    obtain ⟨tail,result⟩ := ih safe (i+1)
    rw [total_cons,Nat.mul_add,← Nat.add_assoc]
    exact ⟨(first.pad _).thenDo tail,result⟩

def ledger (xs : List IDs) (p : Tape) := audit p 0 start xs
def terminal (xs : List IDs) (p : Tape) := finish p 0 start xs

theorem bound (xs : List IDs) (p : Tape) :
    Account (ledger xs p) (2*total ticket xs) (credit (terminal xs p).stack) := by
  have base : ReadyState start := ⟨Nat.zero_lt_one,by intro x h; contradiction⟩
  have h := (audit_bill base p 0 xs).1
  rw [show credit start.stack = 0 from rfl,Nat.zero_add] at h
  exact h

theorem nonempty (xs : List IDs) (p : Tape) :
    total paid (ledger xs p) + credit (terminal xs p).stack ≤ 2*total ticket xs :=
  (bound xs p).spent

theorem comparisons (xs : List IDs) (p : Tape) :
    let m := total ticket xs
    total tests (ledger xs p) ≤ 4*m*(2*m+1).log2 := by
  have cap : total paid (ledger xs p) ≤ 2*total ticket xs :=
    Nat.le_trans (Nat.le_add_right _ _) (nonempty xs p)
  apply Nat.le_trans (bound xs p).keys
  apply Nat.le_trans (Nat.mul_le_mul_left _ cap)
  change 2*(2*total ticket xs+1).log2*(2*total ticket xs) ≤ _
  apply Nat.le_of_eq
  rw [show 4 = 2*2 from rfl]
  ac_rfl

#print axioms regrid_credit
#print axioms round_bill
#print axioms audit_bill
#print axioms bound
#print axioms nonempty
#print axioms comparisons
end Ticket.Machine.Leftist.Trace

