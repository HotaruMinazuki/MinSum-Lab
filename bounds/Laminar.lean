import Std

/-!
Combinatorics behind the offline conversion. The last epoch index is m,
so there are m+1 epochs in this file. Each original sampled lifetime [a,b]
has b ≤ e a. A record born by a is rewritten at most twice in [a,b+1].
All intervals and all comparisons here are inclusive.
-/
namespace Laminar

def Ends (m : Nat) (e : Nat → Nat) : Prop :=
  ∀ i, i ≤ m → i ≤ e i ∧ e i ≤ m

structure Step (m : Nat) (e f : Nat → Nat) (i : Nat) : Prop where
  left : i ≤ f i
  shrinks : f i ≤ e i
  sink : e i = m → f i = m
  jump : e i < m → e i + 1 ≤ f (f i+1)
  early : e i < m → ∀ j, i < j → j ≤ f i → f j < f (f i+1)

def Rule (m : Nat) (e f : Nat → Nat) : Prop :=
  ∀ i, i ≤ m → Step m e f i

theorem first_max (f : Nat → Nat) (a b : Nat) (hab : a ≤ b) :
    ∃ k, a ≤ k ∧ k ≤ b ∧ (∀ j, a ≤ j → j ≤ b → f j ≤ f k) ∧
      (∀ j, a ≤ j → j < k → f j < f k) := by
  induction h : b-a generalizing a with
  | zero =>
    refine ⟨a, Nat.le_refl _, hab, ?_, ?_⟩
    · intro j ha hb
      rw [show j = a by omega]
      exact Nat.le_refl _
    · intros; omega
  | succ n ih =>
    obtain ⟨k, lo, hi, largest, earliest⟩ := ih (a+1) (by omega) (by omega)
    by_cases hx : f k ≤ f a
    · refine ⟨a, Nat.le_refl _, hab, ?_, ?_⟩
      · intro j hj hbj
        by_cases he : j = a
        · rw [he]; exact Nat.le_refl _
        · exact Nat.le_trans (largest j (by omega) hbj) hx
      · intros; omega
    · refine ⟨k, by omega, hi, ?_, ?_⟩
      · intro j hj hbj
        by_cases he : j = a
        · rw [he]; omega
        · exact largest j (by omega) hbj
      · intro j hj hkj
        by_cases he : j = a
        · rw [he]; omega
        · exact earliest j (by omega) hkj

theorem Step.preserves {m i : Nat} {e f g : Nat → Nat}
    (st : Step m e f i) (eq : ∀ j, i ≤ j → g j = f j) : Step m e g i := by
  have hd := eq i (Nat.le_refl _)
  have hf := eq (f i+1) (by have := st.left; omega)
  refine ⟨by rw [hd]; exact st.left, by rw [hd]; exact st.shrinks,
    by rw [hd]; exact st.sink, ?_, ?_⟩
  · rw [hd, hf]; exact st.jump
  · intro he j h1 h2
    rw [hd] at h2
    rw [hd, hf, eq j (by omega)]
    exact st.early he j h1 h2

theorem exists_rule (m : Nat) (e : Nat → Nat) (valid : Ends m e) :
    ∃ f, Rule m e f := by
  have partial_rule : ∀ a : Nat, ∃ f, ∀ i, a ≤ i → i ≤ m → Step m e f i := by
    intro a
    induction h : m+1-a generalizing a with
    | zero => exact ⟨id, fun _ _ _ => by omega⟩
    | succ n ih =>
      have am : a ≤ m := by omega
      obtain ⟨f, steps⟩ := ih (a+1) (by omega)
      obtain ⟨ae, em⟩ := valid a am
      have extend : ∃ g : Nat → Nat, (∀ j, a < j → g j = f j) ∧ Step m e g a := by
        by_cases hm : e a = m
        · let g := fun j => if j = a then m else f j
          refine ⟨g, ?_, ?_⟩
          · intro j hj; simp [g, show j ≠ a by omega]
          · have hg : g a = m := by simp [g]
            exact ⟨by omega, by omega, by omega, by omega, by intros; omega⟩
        · obtain ⟨k, lo, hi, largest, earliest⟩ := first_max f (a+1) (e a+1) (by omega)
          have bound := (steps (e a+1) (by omega) (by omega)).left
          have jump := largest (e a+1) (by omega) (Nat.le_refl _)
          let g := fun j => if j = a then k-1 else f j
          have hg : g a = k-1 := by simp [g]
          have eq : ∀ j, a < j → g j = f j := by
            intro j hj; simp [g, show j ≠ a by omega]
          have hs : g (g a+1) = f k := by
            rw [show g a+1 = k by omega, eq k (by omega)]
          refine ⟨g, eq, by omega, by omega, by omega, by omega, ?_⟩
          intro _ j h1 h2
          rw [hs, eq j h1]
          exact earliest j h1 (by omega)
      obtain ⟨g, eq, st⟩ := extend
      refine ⟨g, ?_⟩
      intro i ha hi
      by_cases he : i = a
      · rw [he]; exact st
      · exact (steps i (by omega) hi).preserves (fun j hj => eq j (by omega))
  obtain ⟨f, h⟩ := partial_rule 0
  exact ⟨f, fun i hi => h i (Nat.zero_le _) hi⟩

def Nested (m : Nat) (f : Nat → Nat) : Prop :=
  ∀ i, i ≤ m → ∀ j, i < j → j ≤ f i → f j ≤ f i

theorem nested {m : Nat} {e f : Nat → Nat} (valid : Ends m e) (h : Rule m e f) :
    Nested m f := by
  intro i
  induction hnum : m-i using Nat.strongRecOn generalizing i with
  | ind n ih =>
    intro hi j ij jf
    have st := h i hi
    have fim := Nat.le_trans st.shrinks (valid i hi).2
    have fjm := Nat.le_trans (h j (by omega)).shrinks (valid j (by omega)).2
    by_cases he : e i = m
    · have := st.sink he; omega
    · have hei := (valid i hi).2
      have hlo := st.early (by omega) j ij jf
      by_cases hj : f j ≤ f i
      · exact hj
      · have hp := ih (m-j) (by omega) j rfl (by omega) (f i+1) (by omega) (by omega)
        omega

-- A new component at i receives this record if no earlier live component
-- starting at or after the record's own insertion still covers i.
def Writes (f : Nat → Nat) (birth i : Nat) : Prop :=
  birth ≤ i ∧ ∀ j, birth ≤ j → j < i → f j < i

theorem unique_component {m : Nat} {e f : Nat → Nat} (valid : Ends m e)
    (rule : Rule m e f) (birth t : Nat) (bt : birth ≤ t) (tm : t ≤ m) :
    ∃ i, Writes f birth i ∧ i ≤ t ∧ t ≤ f i ∧
      ∀ j, Writes f birth j → j ≤ t → t ≤ f j → j = i := by
  have find_first : ∀ a : Nat, a ≤ t →
      ∃ i, a ≤ i ∧ i ≤ t ∧ t ≤ f i ∧ ∀ j, a ≤ j → j < i → f j < t := by
    intro a ha
    induction h : t-a generalizing a with
    | zero =>
      have := (rule t tm).left
      exact ⟨t, ha, Nat.le_refl _, this, by intros; omega⟩
    | succ n ih =>
      by_cases hft : t ≤ f a
      · exact ⟨a, Nat.le_refl _, ha, hft, by intros; omega⟩
      · obtain ⟨i, ai, it, tf, prior⟩ := ih (a+1) (by omega) (by omega)
        refine ⟨i, by omega, it, tf, ?_⟩
        intro j aj ji
        by_cases he : j = a
        · rw [he]; omega
        · exact prior j (by omega) ji
  obtain ⟨i, bi, it, tf, prior⟩ := find_first birth bt
  have hw : Writes f birth i := by
    refine ⟨bi, ?_⟩
    intro j bj ji
    have hp := prior j bj ji
    by_cases hx : f j < i
    · exact hx
    · have := nested valid rule j (by omega) i ji (by omega)
      omega
  refine ⟨i, hw, it, tf, ?_⟩
  intro j hj jt fj
  by_cases hjl : j < i
  · have := hw.2 j hj.1 hjl; omega
  · by_cases hil : i < j
    · have := hj.2 i bi hil; omega
    · omega

theorem two_charge {m : Nat} {e f : Nat → Nat} (valid : Ends m e)
    (rule : Rule m e f) (birth s t : Nat) (bs : birth ≤ s) (st : s ≤ t)
    (tm : t ≤ m) (te : t ≤ e s+1) (write : Writes f birth t) :
    t = s ∨ t = f s+1 := by
  by_cases he : t = s
  · exact Or.inl he
  · have fs := write.2 s bs (by omega)
    have step := rule s (by omega)
    have sm := (valid s (by omega)).2
    have lt : e s < m := by
      by_cases h : e s = m
      · have := step.sink h; omega
      · omega
    have next := step.jump lt
    by_cases hn : t = f s+1
    · exact Or.inr hn
    · have := write.2 (f s+1) (by have := step.left; omega) (by omega)
      omega

#print axioms exists_rule
#print axioms nested
#print axioms unique_component
#print axioms two_charge
end Laminar
