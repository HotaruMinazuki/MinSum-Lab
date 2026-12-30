import Theorem

/-!
Version-local LSM pricing. File membership records the *logical* cover,
including shadowed entries. A build writes the newest representative of
each key in that file. Prices may fall independently (e.g. expiry).
-/
namespace Ticket.LSM
open Machine Machine.Raw


structure Schema where
  key : Nat → Nat
  stamp : Nat → Nat

/-- Only comparisons for the same key are needed. Distinct versions of a
key in one batch can be in any list order. -/
structure Ordered (k : Schema) (xs : List IDs) : Prop where
  unique : ∀ x ∈ xs.flatten, ∀ y ∈ xs.flatten,
    k.key x = k.key y → k.stamp x = k.stamp y → x = y
  later : ∀ x ∈ xs.flatten, ∀ y ∈ xs.flatten,
    k.key x = k.key y → birth xs x < birth xs y → k.stamp x < k.stamp y

def Fresh (k : Schema) (u : IDs) (x : Nat) :=
  ∀ y ∈ u, k.key y = k.key x → k.stamp y ≤ k.stamp x

instance (k : Schema) (u : IDs) (x : Nat) : Decidable (Fresh k u x) := by
  unfold Fresh
  infer_instance

def charge (k : Schema) (p : Nat → Nat) (u : IDs) (x : Nat) : Nat :=
  if Fresh k u x then p x else 0

def localPrice (k : Schema) (p : Nat → Nat) (f : IDs) : Nat :=
  total (charge k p f) f

def down (k : Schema) (xs : List IDs) (p : Nat → Nat → Nat) (i : Nat) :=
  charge k (p i) (arrived xs i)

def frozen (k : Schema) (u : IDs) (f : IDs) : IDs :=
  u.filter (fun x => decide (∃ y ∈ f, Fresh k u y ∧ k.key x = k.key y))

theorem frozen_iff {k : Schema} {u f : IDs} {x : Nat} :
    x ∈ frozen k u f ↔ x ∈ u ∧ ∃ y ∈ f, Fresh k u y ∧ k.key x = k.key y := by
  simp [frozen]

theorem earlier {k : Schema} {a b : IDs} {x : Nat} (small : a ⊆ b)
    (live : Fresh k b x) : Fresh k a x := fun y hy => live y (small hy)

theorem newest (k : Schema) {u : IDs} {x : Nat} (here : x ∈ u) :
    ∃ y ∈ u, Fresh k u y ∧ k.key x = k.key y := by
  induction u generalizing x with
  | nil => contradiction
  | cons a u ih =>
    by_cases good : k.key x = k.key a ∧ Fresh k (a::u) a
    · exact ⟨a,List.mem_cons_self,good.2,good.1⟩
    have some : ∃ z ∈ u, k.key x = k.key z := by
      rcases List.mem_cons.mp here with eq|h
      · subst x
        apply Classical.byContradiction
        intro none
        apply good
        refine ⟨rfl,?_⟩
        intro b hb same
        rcases List.mem_cons.mp hb with rfl|hb
        · exact Nat.le_refl _
        · exact False.elim (none ⟨b,hb,same.symm⟩)
      · exact ⟨x,h,rfl⟩
    obtain ⟨z,hz,hk⟩ := some
    obtain ⟨y,hy,ly,zo⟩ := ih hz
    refine ⟨y,List.mem_cons_of_mem _ hy,?_,hk.trans zo⟩
    intro b hb eq
    rcases List.mem_cons.mp hb with rfl|hb
    · apply Nat.le_of_not_gt
      intro bigger
      apply good
      refine ⟨(hk.trans zo).trans eq.symm,?_⟩
      intro c hc same
      rcases List.mem_cons.mp hc with rfl|hc
      · exact Nat.le_refl _
      · exact Nat.le_trans (ly c hc (same.trans eq)) (Nat.le_of_lt bigger)
    · exact ly b hb eq

theorem arrived_sub (xs : List IDs) (i : Nat) : arrived xs i ⊆ xs.flatten := by
  intro x hx
  obtain ⟨b,hb,xin⟩ := List.mem_flatten.mp hx
  exact List.mem_flatten.mpr ⟨b,(List.take_sublist _ _).subset hb,xin⟩

theorem arrived_nd {xs : List IDs} (unique : valid xs) (i : Nat) :
    (arrived xs i).Nodup := by
  unfold valid at unique
  have hx := congrArg List.flatten (List.take_append_drop (i+1) xs)
  rw [List.flatten_append] at hx
  rw [← hx] at unique
  exact (List.pairwise_append.mp unique).1

theorem grow {xs : List IDs} {i j : Nat} (le : i ≤ j) :
    arrived xs i ⊆ arrived xs j := by
  intro x hx
  obtain ⟨b,hb,xin⟩ := List.mem_flatten.mp hx
  exact List.mem_flatten.mpr
    ⟨b,(List.take_sublist_take_left (Nat.succ_le_succ le)).subset hb,xin⟩

theorem dropping (k : Schema) {xs : List IDs} {p : Nat → Nat → Nat}
    (fall : Falling xs p) : Falling xs (down k xs p) := by
  intro x i j here le inside
  unfold down charge
  by_cases live : Fresh k (arrived xs j) x
  · rw [if_pos live,if_pos (earlier (grow le) live)]
    exact fall here le inside
  · rw [if_neg live]
    exact Nat.zero_le _

/-- The newest global versions present in a file are always charged
by the file-local LSM rule. -/
theorem down_le (k : Schema) {xs : List IDs} {p : Nat → Nat → Nat}
    {i : Nat} {f : IDs} (sub : f ⊆ arrived xs i) :
    total (down k xs p i) f ≤ localPrice k (p i) f := by
  apply total_mono
  intro x _
  unfold down charge
  by_cases live : Fresh k (arrived xs i) x
  · rw [if_pos live,if_pos (earlier sub live)]
    exact Nat.le_refl _
  · rw [if_neg live]
    exact Nat.zero_le _

/-- Charge an item with positive price at most once. The target list is
allowed to have duplicates, which is useful for the image of a map. -/
theorem support {α : Type} [DecidableEq α] {a b : List α} {f g : α → Nat}
    (nd : a.Nodup) (ok : ∀ x ∈ a, 0 < f x → x ∈ b ∧ f x ≤ g x) :
    total f a ≤ total g b := by
  induction a generalizing b with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨no,rest⟩ := List.nodup_cons.mp nd
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ok
    rw [total_cons]
    by_cases pos : 0 < f x
    · obtain ⟨hx,le⟩ := head pos
      rw [total_perm g (List.perm_cons_erase hx),total_cons]
      apply Nat.add_le_add le
      apply ih rest
      intro y hy py
      have ne : y ≠ x := by rintro rfl; exact no hy
      exact ⟨(List.mem_erase_of_ne ne).mpr (tail y hy py).1,(tail y hy py).2⟩
    · rw [Nat.eq_zero_of_not_pos pos,Nat.zero_add]
      exact ih rest tail

theorem fresh_image {k : Schema} {xs : List IDs} (ord : Ordered k xs)
    {u f : IDs} (all : u ⊆ xs.flatten) (sub : f ⊆ u) {x : Nat}
    (hx : x ∈ frozen k u f) (live : Fresh k (frozen k u f) x) :
    x ∈ f ∧ Fresh k u x := by
  obtain ⟨xu,y,yf,ly,eq⟩ := frozen_iff.mp hx
  have yi : y ∈ frozen k u f :=
    frozen_iff.mpr ⟨sub yf,y,yf,ly,rfl⟩
  have same := ord.unique x (all xu) y (all (sub yf)) eq
    (Nat.le_antisymm (ly x xu eq) (live y yi eq.symm))
  subst y
  exact ⟨yf,ly⟩

theorem frozen_le {k : Schema} {xs : List IDs} (ord : Ordered k xs)
    (unique : valid xs) {p : Nat → Nat → Nat} {i : Nat} {f : IDs}
    (sub : f ⊆ arrived xs i) :
    localPrice k (p i) (frozen k (arrived xs i) f) ≤ total (down k xs p i) f := by
  apply support (List.Pairwise.filter _ (arrived_nd unique i))
  intro x hx pos
  unfold charge at pos ⊢
  by_cases live : Fresh k (frozen k (arrived xs i) f) x
  · obtain ⟨xf,xl⟩ := fresh_image ord (arrived_sub xs i) sub hx live
    refine ⟨xf,?_⟩
    simp [live,down,charge,xl]
  · simp [live] at pos

end Ticket.LSM
