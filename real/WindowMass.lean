import LaneEDF
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The local counting argument. Ages and ticks are shifted by a common
origin so all coordinates may be natural numbers, even at the first frame. -/
namespace Ticket.Staged
open Finset

/-- A row carries the receipt from its most recent positive activation.
Use a distinct row identifier inside each birth frame. -/
structure Slot where
  birth : ℕ
  index : ℕ
  issued : ℕ
  tick : ℕ

/-- Receipts assigned to a window. Fresh rows use the right side only.
For equal service ticks, the later receipt must come from a new birth. -/
structure Located {A : Type} (s : Finset A) (f : A → Slot)
    (left duration fresh B : ℕ) : Prop where
  tagged : ∀ i ∈ s, (f i).birth ≤ left →
    left ≤ (f i).issued ∧ (f i).issued ≤ (f i).tick ∧ (f i).tick < left + duration
  recent : ∀ i ∈ s, left < (f i).birth →
    (f i).birth ≤ left + fresh ∧ (f i).index < B
  single : ∀ i ∈ s, ∀ j ∈ s, (f i).birth = (f j).birth →
    (f i).index = (f j).index → i = j
  separated : ∀ i ∈ s, ∀ j ∈ s, (f i).birth ≤ left → (f j).birth ≤ left →
    (f i).tick = (f j).tick →
    i = j ∨ (f i).issued < (f j).birth ∨ (f j).issued < (f i).birth

variable {A : Type} {s : Finset A} {f : A → Slot}
variable {left duration fresh B X q : ℕ}

theorem mass (c : Located s f left duration fresh B) :
    s.card ≤ duration + fresh * B := by
  let early := s.filter (fun i => (f i).birth ≤ left)
  let late := s.filter (fun i => ¬(f i).birth ≤ left)
  have a : early.card ≤ duration := by
    rw [← card_range duration]
    apply card_le_card_of_injOn (fun i => (f i).tick - left)
    · intro i hi
      obtain ⟨mi,bi⟩ := mem_filter.mp hi
      obtain ⟨p,r,t⟩ := c.tagged i mi bi
      exact mem_range.mpr (by omega)
    · intro i hi j hj eq
      obtain ⟨mi,bi⟩ := mem_filter.mp hi
      obtain ⟨mj,bj⟩ := mem_filter.mp hj
      obtain ⟨p,r,_⟩ := c.tagged i mi bi
      obtain ⟨p',r',_⟩ := c.tagged j mj bj
      change (f i).tick - left = (f j).tick - left at eq
      rcases c.separated i mi j mj bi bj (by omega) with e | e | e
      · exact e
      · omega
      · omega
  have b : late.card ≤ fresh * B := by
    let grid := range fresh ×ˢ range B
    have size : grid.card = fresh * B := by simp [grid]
    rw [← size]
    apply card_le_card_of_injOn (fun i => ((f i).birth - left - 1, (f i).index))
    · intro i hi
      obtain ⟨mi,bi⟩ := mem_filter.mp hi
      obtain ⟨e,z⟩ := c.recent i mi (by omega)
      exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr z⟩
    · intro i hi j hj eq
      obtain ⟨mi,bi⟩ := mem_filter.mp hi
      obtain ⟨mj,bj⟩ := mem_filter.mp hj
      obtain ⟨e,z⟩ := Prod.mk.inj eq
      exact c.single i mi j mj (by omega) z
  classical
  have cover : s ⊆ early ∪ late := by
    intro i hi
    by_cases h : (f i).birth ≤ left
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,h⟩)
  have split := (card_le_card cover).trans (card_union_le early late)
  omega

theorem source_prefix (c : Located s f left (2*X) X B) : s.card ≤ (B+2)*X := by
  have h := mass c
  rw [Nat.add_mul, Nat.mul_comm B]
  omega

theorem bucket_bound {total small clipped : ℕ}
    (c : Located s f left (5*q) (3*q) B) (positive : 1 ≤ B)
    (median : small ≤ 2*s.card) (limit : clipped ≤ 2*B*q)
    (partition : total ≤ small + clipped) :
    total ≤ 18*B*q := by
  have h := mass c
  have hq := Nat.mul_le_mul_right q positive
  nlinarith

/-- The earliest endpoint of an inherited base remains inside the new
base window, also when a different base supplies the latest deadline. -/
theorem carried {I : Type} {ids : Finset I} {g d : I → ℕ} {r a : ℕ}
    (ends : ∀ i ∈ ids, r ≤ d i ∧ d i ≤ r + g i)
    (peak : ∃ j ∈ ids, d j = a) (i : I) (hi : i ∈ ids) :
    a + g i ≤ d i + ∑ j ∈ ids, g j := by
  classical
  obtain ⟨j,hj,eq⟩ := peak
  by_cases same : i = j
  · subst j
    have lower := single_le_sum (f := g) (fun _ _ => Nat.zero_le _) hi
    omega
  have subset : ({i,j} : Finset I) ⊆ ids := by
    intro t ht
    rcases mem_insert.mp ht with e|e
    · exact e ▸ hi
    · exact (mem_singleton.mp e) ▸ hj
  have both := sum_le_sum_of_subset_of_nonneg (f := g) subset (fun _ _ _ => Nat.zero_le _)
  rw [sum_pair same] at both
  obtain ⟨l,_⟩ := ends i hi
  obtain ⟨_,h⟩ := ends j hj
  omega

theorem inherit_clock {i a b w d g t : ℕ}
    (inside : d ≤ t + g ∧ t < d) (offset : a + g ≤ d + b)
    (finish : d ≤ a) (pad : i = a + w) :
    i ≤ t + (b+w) ∧ t < i := by omega

theorem add_prefix {r t d x e g p : ℕ}
    (old : d ≤ t+x ∧ t < d) (endpoints : r ≤ d ∧ d ≤ e)
    (len : e ≤ r+g) (size : x ≤ p) :
    e ≤ t+(g+p) ∧ t < e := by omega

#print axioms mass
#print axioms source_prefix
#print axioms bucket_bound
#print axioms carried
#print axioms inherit_clock
#print axioms add_prefix
end Ticket.Staged
