import Pivot
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Union

/-! Two-host lifting of a component family. Images that coincide are charged
only once. A virtual singleton at the start of a block maps to the already
present old file. We assume no laminarity or disjointness of the families. -/
namespace Ticket.Short
open Finset
variable {X : Type} [DecidableEq X]

def attach (b x : X) (B H S : Finset X) :=
  (S ∪ (if b ∈ S then B else ∅)) ∪ (if x ∈ S then H else ∅)

def mass (w : X → ℝ) (S : Finset X) := ∑ i ∈ S, w i

variable {b x : X} {B H S : Finset X} {w : X → ℝ} {ε : ℝ}
  {old now : Finset (Finset X)}

theorem at_start (neq : b ≠ x) (B H : Finset X) :
    attach b x B H {b} = {b} ∪ B := by simp [attach, Ne.symm neq]

theorem retained (b x : X) (B H S : Finset X) : S ⊆ attach b x B H S := by
  intro i hi
  exact mem_union_left _ (mem_union_left _ hi)

theorem every_host (bs : b ∈ S) (y : X) (hy : y ∈ B) :
    y ∈ attach b x B H S := by simp [attach,bs,hy]

theorem coverage (oldRoot : ∃ f ∈ now, b ∈ f)
    (newRoot : ∃ f ∈ now, x ∈ f) (y : X)
    (hy : y ∈ B ∨ y ∈ H ∨ ∃ f ∈ now, y ∈ f) :
    ∃ g ∈ now.image (attach b x B H), y ∈ g := by
  rcases hy with h | h | ⟨s, hs, mem⟩
  · obtain ⟨s, hs, bs⟩ := oldRoot
    exact ⟨_, mem_image_of_mem _ hs, every_host bs y h⟩
  · obtain ⟨s, hs, xs⟩ := newRoot
    exact ⟨_, mem_image_of_mem _ hs, by simp [attach,xs,h]⟩
  · exact ⟨_, mem_image_of_mem _ hs, retained _ _ _ _ s mem⟩

theorem cost_union (nn : ∀ i, 0 ≤ w i) (s t : Finset X) :
    mass w (s ∪ t) ≤ mass w s + mass w t := by
  have h : (∑ i ∈ s ∪ t, w i) + (∑ i ∈ s ∩ t, w i) =
      (∑ i ∈ s, w i) + ∑ i ∈ t, w i := sum_union_inter
  have g : 0 ≤ ∑ i ∈ s ∩ t, w i := sum_nonneg (fun i _ => nn i)
  unfold mass
  linarith

theorem single_lift (nn : ∀ i, 0 ≤ w i) (ne : 0 ≤ ε)
    (diff : b ≠ x) (lb : mass w B ≤ ε * w b) (lh : mass w H ≤ ε * w x)
    (s : Finset X) : mass w (attach b x B H s) ≤ (1+ε) * mass w s := by
  have base : 0 ≤ mass w s := sum_nonneg (fun i _ => nn i)
  have LE : ∀ t : Finset X, t ⊆ s → mass w t ≤ mass w s :=
    fun t sub => sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => nn i)
  by_cases bs : b ∈ s
  · by_cases xs : x ∈ s
    · have u := LE {b,x} (by
        intro i hi
        simp at hi
        rcases hi with rfl | rfl
        · exact bs
        · exact xs)
      simp [mass, diff] at u
      have v := mul_le_mul_of_nonneg_left u ne
      simp only [attach,bs,xs,if_true]
      have j := cost_union nn (s ∪ B) H
      have t := cost_union nn s B
      unfold mass at *
      linarith
    · have u := LE {b} (by simpa using bs)
      have v := mul_le_mul_of_nonneg_left u ne
      simp [attach,bs,xs]
      simp only [mass,sum_singleton] at v
      have h := cost_union nn s B
      unfold mass at *
      linarith
  · by_cases xs : x ∈ s
    · have u := LE {x} (by simpa using xs)
      have v := mul_le_mul_of_nonneg_left u ne
      simp [attach,bs,xs]
      simp only [mass,sum_singleton] at v
      have h := cost_union nn s H
      unfold mass at *
      linarith
    · simp [attach,bs,xs]
      nlinarith

theorem charge_images (f : Finset X → Finset X) (t : Finset (Finset X))
    (pos : ∀ g, 0 ≤ mass w g) :
    (∑ g ∈ t.image f, mass w g) ≤ ∑ s ∈ t, mass w (f s) := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert v t fresh ih =>
    rw [image_insert, sum_insert fresh]
    by_cases old : f v ∈ t.image f
    · rw [insert_eq_of_mem old]
      exact ih.trans (le_add_of_nonneg_left (pos _))
    · rw [sum_insert old]
      exact add_le_add le_rfl ih

theorem transition (nn : ∀ i, 0 ≤ w i) (ne : 0 ≤ ε)
    (diff : b ≠ x) (lb : mass w B ≤ ε * w b) (lh : mass w H ≤ ε * w x)
    (old now : Finset (Finset X)) :
    let f := attach b x B H
    (now.image f).card ≤ now.card ∧
      (∑ g ∈ now.image f \ old.image f, mass w g) ≤
        (1+ε)*(∑ s ∈ now \ old, mass w s) := by
  intro f
  refine ⟨card_image_le, ?_⟩
  have sub : now.image f \ old.image f ⊆ (now \ old).image f := by
    intro g hg
    obtain ⟨i, hi, eq⟩ := mem_image.mp (mem_sdiff.mp hg).1
    have before : i ∉ old := fun h => (mem_sdiff.mp hg).2 (mem_image.mpr ⟨i,h,eq⟩)
    exact mem_image.mpr ⟨i, mem_sdiff.mpr ⟨hi,before⟩, eq⟩
  have pos : ∀ g, 0 ≤ mass w g := fun g => sum_nonneg (fun i _ => nn i)
  calc
    _ ≤ ∑ g ∈ (now \ old).image f, mass w g :=
      sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => pos i)
    _ ≤ ∑ s ∈ now \ old, mass w (f s) :=
      charge_images f _ pos
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum (fun s _ => single_lift nn ne diff lb lh s)

#print axioms at_start
#print axioms retained
#print axioms every_host
#print axioms coverage
#print axioms cost_union
#print axioms single_lift
#print axioms charge_images
#print axioms transition
end Ticket.Short
