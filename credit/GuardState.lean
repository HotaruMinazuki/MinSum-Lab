import GuardBound
import Margin

/-! State for the scheduler with dead whole-file removal. Keep every
positive-price row and never invent or duplicate any row. -/
namespace Ticket.Machine.Guard

def valuable (p : Nat → Nat) : Active := fun x => decide (0 < p x)

def prepare (cut : Nat → Bool) (p : Nat → Nat → Nat) (t : Nat) (bs : List Bank) :=
  if cut t then sweep (valuable (p t)) bs else bs

theorem subset {live : Active} {a b : List Chunk} (ok : Removal live a b) :
    b ⊆ a := by
  obtain ⟨_,eq,_⟩ := ok.deleted
  exact fun _ h => eq.subset (List.mem_append_left _ h)

theorem smaller {live : Active} {a b : List Chunk} (ok : Removal live a b) (t : Nat) :
    mass b ≤ mass a ∧ debt t b ≤ debt t a ∧ b.length ≤ a.length := by
  obtain ⟨gone,p,amount,lease,_⟩ := ok.funds t (fun _ => 0) (by simp)
  have n := p.length_eq
  rw [List.length_append] at n
  omega

theorem prepare_removal (cut : Nat → Bool) (p : Nat → Nat → Nat) (t : Nat) (bs : List Bank) :
    Removal (valuable (p t)) (files bs) (files (prepare cut p t bs)) := by
  rw [prepare]
  split
  · exact removal _ _
  · exact ⟨[],by simp,by simp⟩

structure Weak (m : Model) (s : Clocks) (t : Nat) (bs : List Bank) : Prop where
  valid : ∀ b ∈ bs, Fit m s t b
  quota : ∀ x, (contents (files bs)).count x ≤ if m.born x < t then 1 else 0
  positive : t < m.horizon → ∀ x, m.born x < t → 0 < m.price t x → x ∈ contents (files bs)
  floor : s.floor ≤ t
  unseen : ∀ x, t ≤ m.born x → s.release x ≤ t ∧ s.fence x ≤ t

theorem weaken {m : Model} {s : Clocks} {t : Nat} {bs : List Bank} (ok : State m s t bs) :
    Weak m s t bs := by
  refine ⟨ok.valid,fun x => Nat.le_of_eq (ok.partition x),?_,ok.floor,ok.unseen⟩
  intro _ x h _
  rw [← List.count_pos_iff,ok.partition,if_pos h]
  exact Nat.zero_lt_one

def Demand (m : Model) (t : Nat) (A : Path.Frame) :=
  Path.Unique A ∧ (∀ f ∈ A, f.Nodup ∧ ∀ x ∈ f, m.born x ≤ t) ∧
  ∀ x, m.born x ≤ t → 0 < m.price t x → ∃ f ∈ A, x ∈ f

section
variable {m : Model} {s : Clocks} {t : Nat} {bs : List Bank} {fresh : IDs}
    (st : Weak m s t bs)
include st

theorem Weak.trim (cut : Nat → Bool) : Weak m s t (prepare cut m.price t bs) := by
  have d := prepare_removal cut m.price t bs
  refine ⟨?_,?_,?_,st.floor,st.unseen⟩
  · rw [prepare]
    split
    · exact sweep_fit st.valid _
    · exact st.valid
  · intro x
    obtain ⟨gone,eq,_⟩ := d.deleted
    have h := count_facts eq x
    rw [contents_add,List.count_append] at h
    have prior := st.quota x
    omega
  · intro inside x born price
    have here := st.positive inside x born price
    exact (List.mem_filter.mp (d.rows.mem_iff.mpr
      (List.mem_filter.mpr ⟨here,decide_eq_true price⟩))).1

theorem Weak.plan (batch : Arrival m t fresh) : Plan m s t (takeAll t fresh bs) := by
  apply take_plan st.valid
  intro x hx
  have eq := batch.here hx
  exact ⟨Nat.le_of_eq eq,st.unseen x (Nat.le_of_eq eq.symm)⟩

theorem Weak.counted (batch : Arrival m t fresh) (x : Nat) :
    (takeAll t fresh bs).stacked.count x + (contents (takeAll t fresh bs).saved).count x ≤
      if m.born x < t+1 then 1 else 0 := by
  rw [(take_funds t fresh bs).ids x,batch x]
  have prior := st.quota x
  split <;> split <;> split at prior <;> omega

theorem Weak.once (batch : Arrival m t fresh) : Unique (takeAll t fresh bs) := by
  intro x
  have now := st.counted batch x
  split at now <;> omega

theorem Weak.unseen_next {e : Event} (leg : Legal m s e) (now : e.now = t) :
    ∀ x, t+1 ≤ m.born x → (e.next m s).release x ≤ t+1 ∧
      (e.next m s).fence x ≤ t+1 := by
  intro x new
  obtain ⟨r,f⟩ := st.unseen x (by omega)
  have unseen : ¬ m.born x ≤ e.now := by omega
  have no : ¬e.marks.any (fun a => !a.zero && a.x == x) = true := by
    intro bad
    obtain ⟨a,h,eq⟩ := List.any_eq_true.mp bad
    have ax := beq_iff_eq.mp (Bool.and_eq_true_iff.mp eq).2
    obtain ⟨ready,issue,_⟩ := leg.1 a h
    have born := ready.1.1
    rw [ax] at born
    omega
  simp only [Event.next,if_neg no,if_neg unseen]
  omega

theorem Weak.jump {out : List Bank} (batch : Arrival m t fresh) (stop : t < m.horizon)
    {e : Event} (leg : Legal m s e) (now : e.now = t)
    (cr : Credited m (e.next m s) t ((takeAll t fresh bs).root (m.price t) t)
      (takeAll t fresh bs).saved out) :
    Weak m (e.next m s) (t+1) out ∧ Demand m t (cover out) := by
  have quota : ∀ x, (contents (files out)).count x ≤ if m.born x < t+1 then 1 else 0 := by
    intro x
    rw [cr.ids x]
    exact st.counted batch x
  have positive : ∀ x, m.born x ≤ t → 0 < m.price t x → x ∈ contents (files out) := by
    intro x born live
    rw [← List.count_pos_iff,cr.ids]
    change 0 < (takeAll t fresh bs).stacked.count x +
      (contents (takeAll t fresh bs).saved).count x
    rw [(take_funds t fresh bs).ids x,batch x]
    by_cases bornNow : m.born x = t
    · rw [if_pos bornNow]; omega
    · have here := tagged (st.positive stop x (by omega) live)
      omega
  refine ⟨⟨cr.state,quota,?_,later_floor st.floor now,st.unseen_next leg now⟩,?_⟩
  · intro stopNext x born live
    have drop := m.falling (x:=x) (u:=t) (v:=t+1) (by omega) (by omega) stopNext
    exact positive x (by omega) (by omega)
  · have nd : ∀ x, (contents (files out)).count x ≤ 1 := by
      intro x
      have v := quota x
      split at v <;> omega
    obtain ⟨one,each⟩ := one_frame (fun f h => (bank_nonempty cr.state f h).1) nd
    refine ⟨one,?_,?_⟩
    · intro f hf
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
      refine ⟨each g hg,?_⟩
      intro x hx
      have here := tagged (contents_mem hg hx)
      have limit := quota x
      split at limit <;> omega
    · intro x born live
      obtain ⟨g,hg,here⟩ := List.mem_flatMap.mp (positive x born live)
      exact ⟨_,List.mem_map_of_mem hg,here⟩
end

#print axioms weaken
#print axioms Weak.trim
#print axioms Weak.once
#print axioms Weak.jump
end Ticket.Machine.Guard
