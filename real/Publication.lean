import WindowMass

/-! Version identities do not change when an equal key is inserted.
A node number records the logical merge order, not completion time. -/
namespace Ticket.Staged.Publication
open Finset

variable {V : Type} {tree : ℕ → V → Prop}
  {live : V → Prop} {marks : V → ℕ} {done : ℕ → Prop}

/-- Later intersecting plans contain the earlier support. -/
def Nested (tree : ℕ → V → Prop) :=
  ∀ i j, i ≤ j → ∀ x, tree i x → tree j x → ∀ y, tree i y → tree j y

structure Maximal (tree : ℕ → V → Prop) (live : V → Prop)
    (done : ℕ → Prop) (marks : V → ℕ) : Prop where
  owns : ∀ v, live v → tree (marks v) v
  active : ∀ v, live v → done (marks v)
  greatest : ∀ v, live v → ∀ i, done i → tree i v → i ≤ marks v

noncomputable def publish (tree : ℕ → V → Prop) (marks : V → ℕ) (i : ℕ) (v : V) : ℕ := by
  classical
  exact if tree i v then max (marks v) i else marks v

theorem take_all (lam : Nested tree) (s : Maximal tree live done marks)
    {i : ℕ} {x y : V} (lx : live x) (ly : live y) (target : tree i x)
    (need : marks x < i) (same : marks y = marks x) : tree i y ∧ marks y < i := by
  have old : tree (marks x) y := same ▸ s.owns y ly
  exact ⟨lam _ i need.le x (s.owns x lx) target y old, by omega⟩

theorem all_or_none (lam : Nested tree) (s : Maximal tree live done marks)
    {i : ℕ} {x : V} (lx : live x) (target : tree i x) (need : marks x < i) :
    ∀ y, live y → tree i y → marks y < i := by
  intro y ly member
  apply Nat.lt_of_not_ge
  intro later
  have hit := lam _ _ later y member (s.owns y ly) x target
  have bound := s.greatest x lx _ (s.active y ly) hit
  omega

theorem advance (s : Maximal tree live done marks) (i : ℕ) :
    Maximal tree live (fun n => done n ∨ n = i) (publish tree marks i) := by
  classical
  constructor
  · intro v lv
    unfold publish
    split
    · rw [Nat.max_def]
      split
      · assumption
      · exact s.owns v lv
    · exact s.owns v lv
  · intro v lv
    unfold publish
    split
    · rw [Nat.max_def]
      split
      · exact Or.inr rfl
      · exact Or.inl (s.active v lv)
    · exact Or.inl (s.active v lv)
  · intro v lv j hj h
    unfold publish
    rcases hj with earlier|rfl
    · have h' := s.greatest v lv j earlier h
      split
      · exact h'.trans (le_max_left _ _)
      · exact h'
    · simp [h]

theorem expire {remaining : V → Prop} (s : Maximal tree live done marks)
    (drop : ∀ x, remaining x → live x) : Maximal tree remaining done marks :=
  ⟨fun v h => s.owns v (drop v h), fun v h => s.active v (drop v h),
     fun v h => s.greatest v (drop v h)⟩

theorem compressed_disjoint (lam : Nested tree)
    {i j : ℕ} (order : i < j) (x : V) (chosen : tree i x) (last : ¬tree j x) :
    ∀ y, ¬(tree i y ∧ tree j y) := by
  intro y both
  exact last (lam i j order.le y both.1 both.2 x chosen)

/-- If a live leaf was rerouted to a later request in the same bucket,
publishing that request also settles the earlier one. -/
theorem covered {i j : ℕ} {v : V} (s : Maximal tree live done marks)
    (current : live v) (later : i ≤ j) (through : tree j v) (closed : done j) :
    i ≤ marks v := later.trans (s.greatest v current j closed through)

/-- Restoring a virtual join in logical order can eliminate at most d-1
owners. The old owners outside the touched set remain visible. -/
theorem reduce {old new touched : Finset ℕ} {i d : ℕ}
    (subset : touched ⊆ old) (arity : touched.card ≤ d)
    (kept : old \ touched ⊆ new) (fresh : i ∈ new) (different : i ∉ old) :
    old.card ≤ new.card + (d-1) := by
  have lt : (old \ touched).card < new.card := by
    exact card_lt_card ⟨kept,fun h => different (mem_sdiff.mp (h fresh)).1⟩
  rw [card_sdiff subset] at lt
  have := card_le_card subset
  omega

inductive Restore : ℕ → ℕ → ℕ → Prop where
  | fixed (n) : Restore n n 0
  | join {u v w d rest} : u ≤ v + (d-1) → Restore v w rest →
      Restore u w (d-1+rest)

theorem exposure {u v d : ℕ} (trace : Restore u v d) : u ≤ v + d := by
  induction trace with
  | fixed => omega
  | join _ _ ih => omega

#print axioms take_all
#print axioms all_or_none
#print axioms advance
#print axioms expire
#print axioms compressed_disjoint
#print axioms covered
#print axioms reduce
#print axioms exposure
end Ticket.Staged.Publication
