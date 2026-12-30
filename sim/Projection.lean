import Std

/-!
Frozen projection of arbitrary decreasing-weight covers into paper-LSM covers.
No suffix, disjointness, laminarity or inactivity-on-empty restriction is used.

Component membership is logical. Query cost counts distinct components. Build
cost is proved for every individual record's multiplicity, hence extends to
arbitrary nonnegative weights by multiplication and finite addition.
-/
namespace FrozenProjection
noncomputable section
open Classical

universe u v
variable {α : Type u} {κ : Type v}

abbrev Component (α : Type u) := α → Prop

structure History (α : Type u) (κ : Type v) where
  key : α → κ
  born : α → Nat
  stamp : α → Nat
  chronological : ∀ {x y}, born x < born y → stamp x < stamp y
  unique : ∀ {x y}, key x = key y → stamp x = stamp y → x = y

structure Occ (α : Type u) where
  start : Nat
  body : Component α

variable (h : History α κ)

def latest (t : Nat) (x : α) : Prop :=
  h.born x ≤ t ∧ ∀ y, h.born y ≤ t → h.key y = h.key x → h.stamp y ≤ h.stamp x

def nonred (x : α) (S : Component α) : Prop :=
  S x ∧ ∀ y, S y → h.key y = h.key x → h.stamp y ≤ h.stamp x

def oldCostUnit (t : Nat) (x : α) (S : Component α) : Prop :=
  S x ∧ latest h t x

def image (o : Occ α) : Component α :=
  fun x => h.born x ≤ o.start ∧
    ∃ y, o.body y ∧ latest h o.start y ∧ h.key y = h.key x

theorem image_cost (o : Occ α) (x : α) :
    nonred h x (image h o) ↔ oldCostUnit h o.start x o.body := by
  constructor
  · rintro ⟨⟨hx, y, sy, ly, ky⟩, maximal⟩
    have iy : image h o y := ⟨ly.1, y, sy, ly, rfl⟩
    have yx := maximal y iy ky
    have xy := ly.2 x hx ky.symm
    have eq := h.unique ky (Nat.le_antisymm yx xy)
    rw [← eq]
    exact ⟨sy, ly⟩
  · rintro ⟨sx, lx⟩
    refine ⟨⟨lx.1, x, sx, lx, rfl⟩, ?_⟩
    intro y iy ky
    exact lx.2 y iy.1 ky

/-- Direct lower bound for the same unprojected set. -/
theorem global_cheaper (t : Nat) (S : Component α)
    (legal : ∀ x, S x → h.born x ≤ t) (x : α)
    (hx : oldCostUnit h t x S) : nonred h x S := by
  exact ⟨hx.1, fun y sy ky => hx.2.2 y (legal y sy) ky⟩

def output : List (Occ α) → List (Component α)
  | [] => []
  | o :: rest =>
    if (∃ x, image h o x) ∧ image h o ∉ output rest then
      image h o :: output rest
    else output rest

theorem output_mem (S : Component α) (A : List (Occ α)) :
    S ∈ output h A ↔ (∃ x, S x) ∧ ∃ o ∈ A, image h o = S := by
  induction A with
  | nil => simp [output]
  | cons o tail ih =>
    rw [output]
    split
    · rename_i keep
      constructor
      · intro hs
        rcases List.mem_cons.mp hs with eq | before
        · subst S
          exact ⟨keep.1, o, List.mem_cons_self, rfl⟩
        · obtain ⟨ne, q, hq, eq⟩ := ih.mp before
          exact ⟨ne, q, List.mem_cons_of_mem _ hq, eq⟩
      · rintro ⟨ne, q, hq, eq⟩
        rcases List.mem_cons.mp hq with same | prior
        · subst q
          exact List.mem_cons.mpr (Or.inl eq.symm)
        · exact List.mem_cons_of_mem _ (ih.mpr ⟨ne, q, prior, eq⟩)
    · rename_i skip
      constructor
      · intro hs
        obtain ⟨ne, q, hq, eq⟩ := ih.mp hs
        exact ⟨ne, q, List.mem_cons_of_mem _ hq, eq⟩
      · rintro ⟨ne, q, hq, eq⟩
        rcases List.mem_cons.mp hq with same | prior
        · subst q
          subst S
          exact Classical.byContradiction fun missing => skip ⟨ne, missing⟩
        · exact ih.mpr ⟨ne, q, prior, eq⟩

theorem no_duplicates (A : List (Occ α)) : (output h A).Nodup := by
  induction A with
  | nil => simp [output]
  | cons o tail ih =>
    rw [output]
    split
    · rename_i keep
      exact List.nodup_cons.mpr ⟨keep.2, ih⟩
    · exact ih

theorem read_le (A : List (Occ α)) : (output h A).length ≤ A.length := by
  induction A with
  | nil => exact Nat.le_refl _
  | cons o tail ih =>
    rw [output, List.length_cons]
    split
    · rw [List.length_cons]
      omega
    · omega

def Valid (t : Nat) (A : List (Occ α)) : Prop :=
  (∀ o ∈ A, o.start ≤ t ∧ ∀ x, o.body x → h.born x ≤ o.start) ∧
  (∀ x, h.born x ≤ t → ∃ o ∈ A, o.body x)

/-- A finite key history has a latest version at t whenever it has any. -/
def HasHeads (t : Nat) : Prop :=
  ∀ x, h.born x ≤ t → ∃ y, latest h t y ∧ h.key y = h.key x

theorem head_in (x : α) (lst : List α) (found : ∃ y ∈ lst, h.key y = h.key x) :
    ∃ y ∈ lst, h.key y = h.key x ∧
      ∀ z ∈ lst, h.key z = h.key x → h.stamp z ≤ h.stamp y := by
  induction lst with
  | nil => simp at found
  | cons a tail ih =>
    by_cases has : ∃ q ∈ tail, h.key q = h.key x
    · obtain ⟨q, mem, key, best⟩ := ih has
      by_cases win : h.key a = h.key x ∧ h.stamp q < h.stamp a
      · refine ⟨a, List.mem_cons_self, win.1, ?_⟩
        intro z member kz
        rcases List.mem_cons.mp member with eq | inside
        · subst z
          exact Nat.le_refl _
        · exact Nat.le_trans (best z inside kz) (Nat.le_of_lt win.2)
      · refine ⟨q, List.mem_cons_of_mem _ mem, key, ?_⟩
        intro z member kz
        rcases List.mem_cons.mp member with eq | inside
        · subst z
          exact Nat.le_of_not_gt (fun gt => win ⟨kz, gt⟩)
        · exact best z inside kz
    · obtain ⟨q, mem, key⟩ := found
      rcases List.mem_cons.mp mem with eq | inside
      · subst q
        refine ⟨a, List.mem_cons_self, key, ?_⟩
        intro z member kz
        rcases List.mem_cons.mp member with eq | inside
        · subst z
          exact Nat.le_refl _
        · exact False.elim (has ⟨z, inside, kz⟩)
      · exact False.elim (has ⟨q, inside, key⟩)

theorem finite_heads (t : Nat) (available : List α)
    (exactly : ∀ x, x ∈ available ↔ h.born x ≤ t) : HasHeads h t := by
  intro x live
  obtain ⟨y, mem, key, best⟩ :=
    head_in h x available ⟨x, (exactly x).mpr live, rfl⟩
  exact ⟨y, ⟨(exactly y).mp mem, fun z zt kz =>
    best z ((exactly z).mpr zt) (Eq.trans kz key)⟩, key⟩

theorem covered (t : Nat) (A : List (Occ α)) (valid : Valid h t A)
    (heads : HasHeads h t) (x : α) :
    (∃ S ∈ output h A, S x) ↔ h.born x ≤ t := by
  constructor
  · rintro ⟨S, hs, sx⟩
    obtain ⟨_, o, ho, eq⟩ := (output_mem h S A).mp hs
    subst S
    exact Nat.le_trans sx.1 (valid.1 o ho).1
  · intro xt
    obtain ⟨y, ly, ky⟩ := heads x xt
    obtain ⟨o, ho, sy⟩ := valid.2 y ly.1
    obtain ⟨st, legal⟩ := valid.1 o ho
    have ys := legal y sy
    have old : h.born x ≤ h.born y := by
      have hx := ly.2 x xt ky.symm
      apply Classical.byContradiction
      intro bad
      have htime : h.born y < h.born x := by omega
      have := h.chronological htime
      omega
    have earlier : latest h o.start y := by
      exact ⟨ys, fun z zs kz => ly.2 z (Nat.le_trans zs st) kz⟩
    have sx : image h o x := ⟨Nat.le_trans old ys, y, sy, earlier, ky⟩
    exact ⟨image h o, (output_mem h _ _).mpr ⟨⟨x, sx⟩, o, ho, rfl⟩, sx⟩

def countNew (p : Component α → Prop) (old : List (Component α)) :
    List (Component α) → Nat
  | [] => 0
  | S :: rest =>
    (if S ∉ old ∧ p S then 1 else 0) + countNew p old rest

/-- The birth time of a surviving component never changes. -/
def Coherent (t : Nat) (prev now : List (Occ α)) : Prop :=
  ∀ o ∈ now, (o.body ∈ prev.map Occ.body → o ∈ prev) ∧
              (o.body ∉ prev.map Occ.body → o.start = t)

/-- This updater depends only on the preceding occurrence list and current sets. -/
def retain (t : Nat) (prev : List (Occ α)) (S : Component α) : Occ α :=
  if ok : ∃ o ∈ prev, o.body = S then Classical.choose ok else ⟨t, S⟩

theorem retain_body (t : Nat) (prev : List (Occ α)) (S : Component α) :
    (retain t prev S).body = S := by
  rw [retain]
  split
  · rename_i ok
    exact (Classical.choose_spec ok).2
  · rfl

theorem retain_coherent (t : Nat) (prev : List (Occ α)) (B : List (Component α)) :
    Coherent t prev (B.map (retain t prev)) := by
  intro o ho
  obtain ⟨S, _, eq⟩ := List.mem_map.mp ho
  subst o
  rw [retain_body]
  constructor
  · intro old
    have ok := List.mem_map.mp old
    rw [retain, dif_pos ok]
    exact (Classical.choose_spec ok).1
  · intro absent
    have bad : ¬∃ q ∈ prev, q.body = S := fun witness => absent (List.mem_map.mpr witness)
    rw [retain, dif_neg bad]

theorem retain_valid (t : Nat) (prev : List (Occ α)) (B : List (Component α))
    (old : ∀ o ∈ prev, o.start ≤ t ∧ ∀ x, o.body x → h.born x ≤ o.start)
    (current : ∀ x, (∃ S ∈ B, S x) ↔ h.born x ≤ t) :
    Valid h t (B.map (retain t prev)) := by
  constructor
  · intro o ho
    obtain ⟨S, hs, eq⟩ := List.mem_map.mp ho
    subst o
    rw [retain]
    split
    · rename_i ok
      exact old _ (Classical.choose_spec ok).1
    · exact ⟨Nat.le_refl _, fun x sx => (current x).mp ⟨S, hs, sx⟩⟩
  · intro x xt
    obtain ⟨S, hs, sx⟩ := (current x).mpr xt
    exact ⟨retain t prev S, List.mem_map.mpr ⟨S, hs, rfl⟩, by rw [retain_body]; exact sx⟩

theorem original_lower (t : Nat) (x : α) (prev now : List (Component α))
    (legal : ∀ S ∈ now, ∀ z, S z → h.born z ≤ t) :
    countNew (oldCostUnit h t x) prev now ≤ countNew (nonred h x) prev now := by
  induction now with
  | nil => exact Nat.le_refl _
  | cons S tail ih =>
    have step := legal S List.mem_cons_self
    have rest := ih (fun q hq => legal q (List.mem_cons_of_mem _ hq))
    rw [countNew, countNew]
    split
    · rename_i fresh
      rw [if_pos (And.intro fresh.1 (global_cheaper h t S step x fresh.2))]
      omega
    · omega

theorem new_item_le (t : Nat) (x : α) (prev now : List (Occ α))
    (coherent : Coherent t prev now) :
    countNew (nonred h x) (output h prev) (output h now) ≤
      countNew (oldCostUnit h t x) (prev.map Occ.body) (now.map Occ.body) := by
  induction now with
  | nil => exact Nat.le_refl _
  | cons o tail ih =>
    have step := coherent o List.mem_cons_self
    have rest := ih (fun q hq => coherent q (List.mem_cons_of_mem _ hq))
    rw [output, List.map_cons, countNew]
    split
    · rw [countNew]
      have implication : image h o ∉ output h prev ∧ nonred h x (image h o) →
          o.body ∉ prev.map Occ.body ∧ oldCostUnit h t x o.body := by
        rintro ⟨fresh, non⟩
        have absent : o.body ∉ prev.map Occ.body := by
          intro alive
          exact fresh ((output_mem h _ _).mpr ⟨⟨x, non.1⟩, o, step.1 alive, rfl⟩)
        have eq := step.2 absent
        refine ⟨absent, ?_⟩
        rw [← eq]
        exact (image_cost h o x).mp non
      split
      · rename_i fresh
        rw [if_pos (implication fresh)]
        omega
      · omega
    · omega

#print axioms image_cost
#print axioms global_cheaper
#print axioms no_duplicates
#print axioms read_le
#print axioms finite_heads
#print axioms covered
#print axioms retain_coherent
#print axioms retain_valid
#print axioms original_lower
#print axioms new_item_le

end
end FrozenProjection
