import Std

/-! Prefix potential for a single reclaim queue. Retirement includes
cancellation by an ordinary merge. No payload copy is refunded. -/
namespace Ticket.Staged.Reclaim

structure State where
  stale : Nat
  busy : Nat
  copied : Nat
  births : Nat
  keys : Nat

def Safe (s : State) : Prop :=
  s.busy ≤ s.stale ∧ s.busy ≤ s.keys ∧
  s.stale ≤ s.keys + s.busy ∧
  s.copied + s.stale ≤ s.births + s.busy

def zero : State := ⟨0,0,0,0,0⟩

theorem init : Safe zero := by simp [Safe,zero]

/-- The birth field in a retiring phase includes externally reported
invalidations for this local lemma. The global argument tags invalidated
rows by their distinct original births. -/
structure Change (budget : Nat) (s t : State) where
  issued : Nat
  paid : Nat
  removed : Nat
  closed : Nat
  peak : issued ≤ budget
  canCopy : paid ≤ budget
  birth : t.births = s.births + issued
  expense : t.copied = s.copied + paid
  expired : t.stale + removed ≤ s.stale + issued
  canceled : closed ≤ removed
  progress : t.busy + closed = s.busy + paid
  residual : t.busy ≤ t.stale
  small : t.busy ≤ t.keys
  capacity : s.keys ≤ t.keys
  drained : paid < budget → t.stale ≤ t.keys

theorem step {B : Nat} {s t : State} (c : Change B s t) (safe : Safe s) : Safe t := by
  obtain ⟨_,_,prev,account⟩ := safe
  obtain ⟨i,p,d,x,lim,_,born,paid,stale,cancel,progress,residual,size,mono,drain⟩ := c
  refine ⟨residual,size,?_,?_⟩
  · by_cases empty : p < B
    · have := drain empty
      omega
    · omega
  · omega

inductive Reach (budget : Nat) : State → Prop where
  | start : Reach budget zero
  | next {s t} : Reach budget s → Change budget s t → Reach budget t

theorem paid {B : Nat} {s : State} (path : Reach B s) :
    s.copied ≤ s.births ∧ s.stale ≤ 2*s.keys := by
  have h : Safe s := by
    induction path with
    | start => exact init
    | next _ c ih => exact step c ih
  unfold Safe at h
  omega

/-- Distinct invalidated initial copies, rather than expiration notifications,
give a separate accounting bound at phase retirement. -/
theorem retire {paid done paidBusy stale dead births : Nat}
    (split : paid = done + paidBusy) (closed : done + stale ≤ dead)
    (still : paidBusy ≤ stale) (unique : dead ≤ births) : paid ≤ births := by omega

theorem quota {q B size spent : Nat} (s : size ≤ q*(18*B))
    (budget : spent = min size (18*B)) (pos : 0 < q) :
    size-spent ≤ (q-1)*(18*B) := by
  have eq : q * (18*B) = (q-1)*(18*B) + 18*B := by
    conv => lhs; rw [← Nat.sub_add_cancel pos, Nat.add_mul, Nat.one_mul]
  omega

theorem paced {q B size rate paid : Nat} (s : size ≤ q*(18*B))
    (rounded : (rate-1)*q < size ∨ rate = 0) (cover : size ≤ rate*q)
    (work : min size rate ≤ paid) (pos : 0 < q) :
    rate ≤ 18*B ∧ size-paid ≤ (q-1)*(18*B) := by
  have le : rate ≤ 18*B := by
    rcases rounded with round|zeroRate
    · rw [Nat.mul_comm] at s
      have h := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le round s)
      omega
    · omega
  have h := Nat.mul_le_mul_left (q-1) le
  have eq : rate*q = (q-1)*rate + rate := by
    conv => lhs; rw [Nat.mul_comm, ← Nat.sub_add_cancel pos, Nat.add_mul, Nat.one_mul]
  omega

#print axioms init
#print axioms step
#print axioms paid
#print axioms retire
#print axioms quota
#print axioms paced
end Ticket.Staged.Reclaim
