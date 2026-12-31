import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Demand-bound test for a lane of unit transfers, including early service.
A token is one read or one write. A future completion time beyond the tested
horizon can represent a token still outstanding at truncation. -/
namespace Ticket.Staged
open Finset
variable {J : Type}

def window (s : Finset J) (start due : J → ℕ) (l r : ℕ) : Finset J :=
  s.filter (fun i => l ≤ start i ∧ due i ≤ r)

def served (s : Finset J) (done due : J → ℕ) (t r : ℕ) : Finset J :=
  s.filter (fun i => done i = t ∧ due i ≤ r)

/-- A late urgent transfer forces a full frame of work with no later deadline.
There is no lower bound on the service time of an early transfer. -/
def Priority (s : Finset J) (start due done : J → ℕ) (cap endTime : ℕ) : Prop :=
  ∀ t < endTime, ∀ i ∈ s, start i ≤ t → t < done i →
      cap ≤ (served s done due t (due i)).card

def Fits (s : Finset J) (start due : J → ℕ) (cap endTime : ℕ) : Prop :=
  ∀ l r, l < r → r ≤ endTime → (window s start due l r).card ≤ cap * (r-l)

theorem edf {s : Finset J} {start due done : J → ℕ} {cap endTime : ℕ}
    (length : ∀ i ∈ s, start i < due i)
    (priority : Priority s start due done cap endTime)
    (fits : Fits s start due cap endTime) :
    ∀ j ∈ s, due j ≤ endTime → done j < due j := by
  intro j hj horizon
  by_contra late
  let r := due j
  have hjr : start j < r := length j hj
  let quiet := fun u => ∀ i ∈ s, due i ≤ r → start i < u → done i < u
  classical
  let cuts := (range (start j + 1)).filter quiet
  have ne : cuts.Nonempty := by
    refine ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩⟩
    intro i _ _ h
    omega
  let l := cuts.max' ne
  obtain ⟨lm,lq⟩ := mem_filter.mp (show l ∈ cuts from max'_mem cuts ne)
  have ll : l ≤ start j := Nat.le_of_lt_succ (mem_range.mp lm)
  have busy : ∀ t ∈ Ico l r, cap ≤ (served s done due t r).card := by
    intro t ht
    obtain ⟨lt,tr⟩ := mem_Ico.mp ht
    have urgent : ∃ i ∈ s, due i ≤ r ∧ start i ≤ t ∧ t < done i := by
      by_cases h : start j ≤ t
      · exact ⟨j, hj, le_rfl, h, lt_of_lt_of_le tr (le_of_not_gt late)⟩
      · apply Classical.byContradiction
        intro impossible
        have next : t + 1 ∈ cuts := by
          refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
          intro i hi d a
          by_contra b
          exact impossible ⟨i,hi,d,by omega,by omega⟩
        have : t + 1 ≤ l := le_max' cuts _ next
        omega
    obtain ⟨i,hi,d,a,b⟩ := urgent
    apply le_trans (priority t (lt_of_lt_of_le tr horizon) i hi a b)
    apply card_le_card
    intro x hx
    obtain ⟨mem,e,z⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem,e,z.trans d⟩
  let jobs := fun t => served s done due t r
  let all := (Ico l r).biUnion jobs
  have uniq : Set.PairwiseDisjoint ↑(Ico l r) jobs := by
    intro a _ b _ ab
    apply disjoint_left.mpr
    intro x xa xb
    exact ab ((mem_filter.mp xa).2.1.symm.trans (mem_filter.mp xb).2.1)
  have many : cap * (r-l) ≤ all.card := by
    change cap * (r-l) ≤ ((Ico l r).biUnion jobs).card
    rw [card_biUnion uniq]
    have bound := Finset.sum_le_sum busy
    simpa [jobs, Nat.card_Ico, Nat.mul_comm] using bound
  have sub : all ⊆ window s start due l r := by
    intro i hi
    obtain ⟨t,ht,hit⟩ := mem_biUnion.mp hi
    obtain ⟨mem,fin,d⟩ := mem_filter.mp hit
    refine mem_filter.mpr ⟨mem,?_,d⟩
    apply Nat.le_of_not_gt
    intro lack
    have h := lq i mem d lack
    have := (mem_Ico.mp ht).1
    omega
  have missed : j ∉ all := by
    intro h
    obtain ⟨t,ht,mem⟩ := mem_biUnion.mp h
    exact late ((mem_filter.mp mem).2.1.trans_lt (mem_Ico.mp ht).2)
  have strict : all.card < (window s start due l r).card :=
    card_lt_card ⟨sub, fun back => missed (back (mem_filter.mpr ⟨hj,ll,le_rfl⟩))⟩
  exact (not_lt_of_ge (fits l r (lt_of_le_of_lt ll hjr) horizon)) (many.trans_lt strict)

#print axioms edf
end Ticket.Staged
