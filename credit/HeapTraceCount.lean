import HeapTraceLive
import HeapMeter

/-! Validation of the new per-meld trace against the earlier count
of all meld invocations, including zero-comparison invocations. -/
namespace Ticket.Machine.Leftist.Trace
open Raw.Fractional

theorem drain_length (h : Heap) : (draining h).length = Cost.drainCalls h := by
  induction h using drain.induct with
  | case1 => rw [draining,Cost.drainCalls]; rfl
  | case2 i x l r ih => rw [draining,Cost.drainCalls,List.length_append,ih]; rfl

theorem due_length (t : Nat) (h : Heap) : (releasing t h).length = Cost.dueCalls t h := by
  induction h using drain.induct with
  | case1 => rw [releasing,Cost.dueCalls]; rfl
  | case2 i x l r ih =>
    rw [releasing,Cost.dueCalls]
    split
    · rw [List.length_append,ih]; rfl
    · rfl

theorem pack_length (h : Heap) (n : Nat) : (packing h n).length = Cost.packCalls h n := by
  induction h using drain.induct generalizing n with
  | case1 => rw [packing,Cost.packCalls]; rfl
  | case2 i x l r ih =>
    rw [packing,Cost.packCalls]
    split
    · rw [List.length_append,ih]; rfl
    · rfl

theorem wake_length (t : Nat) (b : Pool) : (waking t b).length = Cost.wakeCalls t b := by
  rw [waking,Cost.wakeCalls]
  split
  · exact drain_length _
  · exact due_length _ _

theorem gather_length (t : Nat) (fresh : IDs) (ps : List Pool) :
    (gathering t fresh ps).length = Cost.gatherCalls t ps := by
  induction ps with
  | nil => rfl
  | cons b ps ih =>
    simp only [gathering,Cost.gatherCalls,List.length_append,ih,wake_length,use,List.length_cons,
      List.length_nil]
    omega

theorem fuse_length (ps : List Pool) : (fusing ps).length = Cost.fuseCalls ps := by
  induction ps with
  | nil => rfl
  | cons b ps ih =>
    simp only [fusing,Cost.fuseCalls,List.length_append,ih,use,List.length_cons,List.length_nil]
    omega

theorem emit_length (b : Batch) (p : Nat → Nat) (t : Nat) :
    (emitting b p t).length = Cost.emitCalls b p t := by
  simp only [emitting,Cost.emitCalls]
  split
  · rfl
  · simp only [List.length_append,fuse_length,pack_length,use,List.length_cons,List.length_nil]
    omega

theorem update_length (t : Nat) (p : Nat → Nat) (fresh : IDs) (s : Deck) :
    (updating t p fresh s).length = Cost.updateCalls t p fresh s := by
  rw [updating,Cost.updateCalls,List.length_append,gather_length,emit_length]

theorem rotate_length (p : Nat → Nat) (t n : Nat) (h : Cell) (s : Deck) :
    (rotating p t n h s).length = Cost.rotateCalls p t n h s := by
  simp only [rotating,Cost.rotateCalls]
  repeat' first | rfl | exact update_length _ _ _ _ | split

theorem pick_length (p : Nat → Nat) (t n : Nat) (s : Deck) :
    (picking p t n s).length = Cost.pickCalls p t n s := by
  unfold picking Cost.pickCalls
  split
  · rfl
  · cases s with
    | nil => exact update_length _ _ _ _
    | cons h s => exact rotate_length _ _ _ _ _

theorem skip_length (p : Nat → Nat) (t : Nat) (s : Deck) (n : Nat) :
    (skipping p t s n).length = Cost.skipCalls p t s n := by
  induction n using Nat.strongRecOn generalizing t s with
  | ind n ih =>
    rw [skipping,Cost.skipCalls]
    by_cases more : 0 < n
    · rw [dif_pos more,dif_pos more,List.length_append,pick_length]
      let h := pick p t n more s
      have few : n-h.ticks < n := by have := h.pos; omega
      rw [ih _ few]
    · rw [dif_neg more,dif_neg more]; rfl

theorem block_length (p : Nat → Nat) (t : Nat) (fresh : IDs) (s : Deck) (n : Nat) :
    (segment p t fresh s n).length = Cost.blockCalls p t fresh s n := by
  cases n with
  | zero => rfl
  | succ n => rw [segment,Cost.blockCalls,List.length_append,update_length,skip_length]

theorem round_length (c : Controller) (i : Nat) (fresh : IDs) (fees : Nat → Fee) :
    (round c i fresh fees).length = Cost.nextCalls c i fresh fees :=
  block_length _ _ _ _ _

theorem audit_length (p : Tape) (i : Nat) (c : Controller) (xs : List IDs) :
    (audit p i c xs).length = Cost.audit p i c xs := by
  induction xs generalizing i c with
  | nil => rfl
  | cons fresh xs ih => rw [audit,Cost.audit,List.length_append,round_length,ih]

theorem length (xs : List IDs) (p : Tape) : (ledger xs p).length = Cost.melds xs p :=
  audit_length p 0 start xs

theorem all_calls {xs : List IDs} (u : Raw.valid xs) (p : Tape) :
    (ledger xs p).length + 24*Jump.rank (timed xs p).final.pools ≤
      24*xs.length + 46*total ticket xs := by
  rw [length]
  have one := Cost.meld_bound u p
  have two := timed_bound xs p
  omega

#print axioms update_length
#print axioms skip_length
#print axioms length
#print axioms all_calls
end Ticket.Machine.Leftist.Trace

