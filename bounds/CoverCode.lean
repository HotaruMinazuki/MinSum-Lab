import Std

/-!
Integer form of a lower-bound certificate. A pattern is indexed by component
occurrences. The cover of the preceding prefix fixes bits to true, components
ever containing the next item fix bits to false. The only cross-index premise
is that the earlier item occurs in some component used by the later cover.
The analytic reduction from a competitive bound to prefix cost bounds is in
the accompanying note. No Mathlib is needed.
-/
namespace CoverCode

abbrev Pattern := List (Option Bool)
abbrev Word := List Bool

def total {α : Type} (xs : List α) (f : α → Nat) := (xs.map f).sum

@[simp] theorem total_nil {α : Type} (f : α → Nat) :
    total [] f = 0 := by simp [total]
@[simp] theorem total_cons {α : Type} (x : α) (xs : List α) (f : α → Nat) :
    total (x :: xs) f = f x + total xs f := by simp [total]

theorem total_append {α : Type} (xs ys : List α) (f : α → Nat) :
    total (xs ++ ys) f = total xs f + total ys f := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

theorem total_map {α β : Type} (xs : List α) (f : α → β) (g : β → Nat) :
    total (xs.map f) g = total xs (fun x => g (f x)) := by
  simp [total, Function.comp_def]

theorem total_add {α : Type} (xs : List α) (f g : α → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [total_cons, ih]; omega

theorem total_zero {α : Type} (xs : List α) (f : α → Nat)
    (h : ∀ x ∈ xs, f x = 0) : total xs f = 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hh : f x = 0 := h x (by simp)
    have ht : ∀ y ∈ xs, f y = 0 := fun y hy => h y (by simp [hy])
    simp [hh, ih ht]

theorem total_le_len {α : Type} (xs : List α) (f : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ 1) : total xs f ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hh : f x ≤ 1 := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [total_cons, List.length_cons]
    omega

theorem swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    total xs (fun x => total ys (f x)) =
    total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil => simp; exact (total_zero ys _ (by simp)).symm
  | cons x xs ih => simp only [total_cons, ih, total_add]

def words : Nat → List Word
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)

@[simp] theorem words_length (n : Nat) : (words n).length = 2^n := by
  induction n with
  | zero => simp [words]
  | succ n ih => simp [words, ih, Nat.pow_succ, Nat.mul_two]

def hit : Pattern → Word → Nat
  | [], [] => 1
  | none :: p, _ :: w => hit p w
  | some b :: p, v :: w => if b = v then hit p w else 0
  | _, _ => 0

def holes : Pattern → Nat
  | [] => 0
  | none :: p => holes p + 1
  | some _ :: p => holes p

def cost : Pattern → Nat
  | [] => 0
  | none :: p => cost p
  | some _ :: p => cost p + 1

theorem len_eq (p : Pattern) : p.length = cost p + holes p := by
  induction p with
  | nil => simp [cost, holes]
  | cons b p ih => cases b <;> simp [holes, cost] <;> omega

theorem hit_small (p : Pattern) (w : Word) : hit p w ≤ 1 := by
  induction p generalizing w with
  | nil => cases w <;> simp [hit]
  | cons b p ih =>
    cases w with
    | nil => cases b <;> simp [hit]
    | cons v w =>
      cases b <;> simp [hit]
      · exact ih w
      · split <;> first | exact ih w | omega

theorem mass (p : Pattern) :
    total (words p.length) (hit p) = 2^(holes p) := by
  induction p with
  | nil => simp [words, hit, holes]
  | cons b p ih =>
    simp only [List.length_cons, words, total_append, total_map]
    have hz : total (words p.length) (fun _ => 0) = 0 :=
      total_zero _ _ (by simp)
    cases b with
    | none => simp [hit, holes, ih, Nat.pow_succ, Nat.mul_two]
    | some b => cases b <;> simp [hit, holes, ih, hz]

def separates (p q : Pattern) : Prop :=
  ∃ i : Nat, p[i]? = some (some false) ∧ q[i]? = some (some true)

theorem incompatible (p q : Pattern) (w : Word) (sep : separates p q) :
    hit p w = 0 ∨ hit q w = 0 := by
  obtain ⟨i, hp, hq⟩ := sep
  induction i generalizing p q w with
  | zero =>
    cases p <;> cases q <;> simp at hp hq
    subst_vars
    cases w with
    | nil => simp [hit]
    | cons v w => cases v <;> simp [hit]
  | succ i ih =>
    cases p with
    | nil => simp at hp
    | cons b p =>
      cases q with
      | nil => simp at hq
      | cons c q =>
        simp only [List.getElem?_cons_succ] at hp hq
        cases w with
        | nil => cases b <;> cases c <;> simp [hit]
        | cons v w =>
          rcases ih p q w hp hq with h|h
          · left; cases b <;> simp [hit, h]
          · right; cases c <;> simp [hit, h]

theorem one_match (ps : List Pattern) (w : Word) (h : ps.Pairwise separates) :
    total ps (fun p => hit p w) ≤ 1 := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp h
    by_cases h0 : hit p w = 0
    · simpa [h0] using ih tail
    · have hz : total ps (fun q => hit q w) = 0 :=
        total_zero _ _ (fun q hq => (incompatible p q w (head q hq)).resolve_left h0)
      simpa [hz] using hit_small p w

theorem kraft (ps : List Pattern) (n : Nat)
    (lengths : ∀ p ∈ ps, p.length = n) (h : ps.Pairwise separates) :
    total ps (fun p => 2^(holes p)) ≤ 2^n := by
  have eq : total ps (fun p => 2^(holes p)) =
      total ps (fun p => total (words n) (hit p)) := by
    clear h
    induction ps with
    | nil => simp
    | cons p ps ih =>
      have len := lengths p (by simp)
      have hm := mass p
      rw [len] at hm
      have ht := ih (fun q hq => lengths q (by simp [hq]))
      simp only [total_cons, hm, ht]
  rw [eq, swap]
  have H := total_le_len (words n) (fun w => total ps (fun p => hit p w))
             (fun w _ => one_match ps w h)
  simpa using H

theorem tangent (p : Pattern) (n l : Nat) (len : p.length = n) (hl : l ≤ n) :
    (l+1)*2^(n-l) ≤ cost p * 2^(n-l) + 2^(holes p) := by
  have eq := len_eq p
  by_cases h : cost p ≤ l
  · have hx : l-cost p + 1 ≤ 2^(l-cost p) := Nat.lt_two_pow_self
    have hy := Nat.mul_le_mul_right (2^(n-l)) hx
    rw [← Nat.pow_add, show l-cost p + (n-l) = holes p by omega] at hy
    rw [show l + 1 = cost p + (l-cost p+1) by omega, Nat.add_mul]
    exact Nat.add_le_add_left hy _
  · have hx := Nat.mul_le_mul_right (2^(n-l)) (show l+1 ≤ cost p by omega)
    exact Nat.le_trans hx (Nat.le_add_right _ _)

theorem coding_lower_bound (ps : List Pattern) (n l : Nat)
    (lengths : ∀ p ∈ ps, p.length = n) (h : ps.Pairwise separates)
    (hl : l ≤ n) (hm : 2^l ≤ ps.length) :
    ps.length * l ≤ total ps cost := by
  have bound := kraft ps n lengths h
  have hx : ps.length * (l+1) * 2^(n-l) ≤
      total ps cost * 2^(n-l) + total ps (fun p => 2^(holes p)) := by
    clear hm bound h
    induction ps with
    | nil => simp
    | cons p ps ih =>
      have hp := tangent p n l (lengths p (by simp)) hl
      rw [Nat.add_mul, Nat.one_mul] at hp
      have ht := ih (fun q hq => lengths q (by simp [hq]))
      simp only [List.length_cons, total_cons, Nat.add_mul, Nat.one_mul]
      omega
  have hy := Nat.mul_le_mul_right (2^(n-l)) hm
  rw [← Nat.pow_add, show l+(n-l) = n by omega] at hy
  apply Nat.le_of_mul_le_mul_right (c := 2^(n-l)) _ (Nat.pow_pos (by decide))
  rw [Nat.mul_add, Nat.mul_one, Nat.add_mul] at hx
  omega

#print axioms kraft
#print axioms coding_lower_bound
end CoverCode
