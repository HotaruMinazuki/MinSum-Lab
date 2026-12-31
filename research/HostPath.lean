import TwoHost

/-! Per-path billing of a block and the arbitrary-cover projection used
before the first rewrite of the free principal. -/
namespace Ticket.Short
open Finset
variable {X : Type} [DecidableEq X]

def changes (w : X → ℝ) (old new : Finset (Finset X)) :=
  ∑ s ∈ new \ old, mass w s

def path (w : X → ℝ) (old : Finset (Finset X)) : List (Finset (Finset X)) → ℝ
  | [] => 0
  | new :: rest => changes w old new + path w new rest

variable {b x : X} {B H : Finset X} {w : X → ℝ} {ε : ℝ}

theorem host_path (nn : ∀ i, 0 ≤ w i) (ne : 0 ≤ ε)
    (diff : b ≠ x) (lb : mass w B ≤ ε * w b) (lh : mass w H ≤ ε * w x)
    (old : Finset (Finset X)) (cs : List (Finset (Finset X))) :
    let lift := fun v : Finset (Finset X) => v.image (attach b x B H)
    path w (lift old) (cs.map lift) ≤ (1+ε) * path w old cs := by
  intro lift
  induction cs generalizing old with
  | nil => simp [path]
  | cons s cs ih =>
    simp only [List.map_cons, path, mul_add]
    exact add_le_add (transition nn ne diff lb lh old s).2 (ih s)

/-- Deletion before applying the map removes one *physical* occupied slot,
even when another component also covers the old principal. -/
def project (rows : Finset X) (cs : Finset (Finset X)) :=
  (cs.image (fun s => s ∩ rows)).erase ∅

theorem projected_mem {rows s : Finset X} {cs : Finset (Finset X)} :
    s ∈ project rows cs ↔ s ≠ ∅ ∧ ∃ g ∈ cs, g ∩ rows = s := by
  rw [project, mem_erase, mem_image]

theorem projected_cover {rows : Finset X} {cs : Finset (Finset X)}
    {y : X} (kept : y ∈ rows) (seen : ∃ s ∈ cs, y ∈ s) :
    ∃ g ∈ project rows cs, y ∈ g := by
  obtain ⟨s, hs, hy⟩ := seen
  have inBoth : y ∈ s ∩ rows := mem_inter.mpr ⟨hy,kept⟩
  exact ⟨s ∩ rows, projected_mem.mpr ⟨nonempty_iff_ne_empty.mp ⟨y,inBoth⟩,
    s, hs, rfl⟩, inBoth⟩

theorem one_slot {rows file : Finset X} {now : Finset (Finset X)}
    (old : file ∈ now) (blank : file ∩ rows = ∅) :
    (project rows now).card < now.card := by
  have hit : (∅ : Finset X) ∈ now.image (fun s => s ∩ rows) :=
    mem_image.mpr ⟨file,old,blank⟩
  exact lt_of_lt_of_le (card_erase_lt_of_mem hit) card_image_le

theorem project_bill (nn : ∀ i, 0 ≤ w i) (rows : Finset X)
    (prev now : Finset (Finset X)) :
    changes w (project rows prev) (project rows now) ≤ changes w prev now := by
  let f : Finset X → Finset X := fun s => s ∩ rows
  have pos : ∀ g, 0 ≤ mass w g := fun g => sum_nonneg (fun i _ => nn i)
  have sub : project rows now \ project rows prev ⊆ (now \ prev).image f := by
    intro g hg
    obtain ⟨nz,i,hi,eq⟩ := projected_mem.mp (mem_sdiff.mp hg).1
    have n : i ∉ prev := fun h => (mem_sdiff.mp hg).2
      (projected_mem.mpr ⟨nz,i,h,eq⟩)
    exact mem_image.mpr ⟨i,mem_sdiff.mpr ⟨hi,n⟩,eq⟩
  calc
    _ ≤ ∑ g ∈ (now \ prev).image f, mass w g :=
      sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => pos i)
    _ ≤ ∑ s ∈ now \ prev, mass w (f s) := charge_images f _ pos
    _ ≤ _ := by
      apply sum_le_sum
      intro s _
      exact sum_le_sum_of_subset_of_nonneg inter_subset_left (fun i _ _ => nn i)

theorem project_path (nn : ∀ i, 0 ≤ w i) (rows : Finset X)
    (old : Finset (Finset X)) (cs : List (Finset (Finset X))) :
    path w (project rows old) (cs.map (project rows)) ≤ path w old cs := by
  induction cs generalizing old with
  | nil => simp [path]
  | cons s cs ih =>
    simp only [List.map_cons,path]
    exact add_le_add (project_bill nn rows old s) (ih s)

#print axioms host_path
#print axioms projected_mem
#print axioms projected_cover
#print axioms one_slot
#print axioms project_bill
#print axioms project_path
end Ticket.Short
