import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! One decision cut in a bounded-memory dictionary. All data-dependent
persistent control is part of the state. No restriction on disk layout.
The key and value alphabets and the state space are finite. -/
namespace Ticket.External
open Finset Fintype
noncomputable section

variable {K V S : Type} [Fintype K] [Fintype V] [Fintype S]
  [DecidableEq K] [DecidableEq S]

def Sound (enc : (K → V) → S) (hits : S → Finset K) (out : S → K → V) :=
  ∀ x i, i ∈ hits (enc x) → out (enc x) i = x i

def fiber (enc : (K → V) → S) (s : S) := Finset.univ.filter (fun x => enc x = s)

omit [Fintype S] in
theorem compress {enc : (K → V) → S} {hits : S → Finset K} {out : S → K → V}
    (correct : Sound enc hits out) (s : S) :
    (fiber enc s).card ≤ Fintype.card V ^ (Fintype.card K - (hits s).card) := by
  let rest := univ \ hits s
  let restrict : ↥(fiber enc s) → (↥rest → V) := fun x k => x.val k.val
  have injective : Function.Injective restrict := by
    intro x y same
    apply Subtype.ext
    funext i
    by_cases here : i ∈ hits s
    · have a : enc x.val = s := (mem_filter.mp x.property).2
      have b : enc y.val = s := (mem_filter.mp y.property).2
      have xa := correct x.val i (by rw [a]; exact here)
      have yb := correct y.val i (by rw [b]; exact here)
      rw [a] at xa
      rw [b] at yb
      exact xa.symm.trans yb
    · have member : i ∈ rest := mem_sdiff.mpr ⟨mem_univ _,here⟩
      exact congrFun same ⟨i,member⟩
  have small := Fintype.card_le_of_injective restrict injective
  rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_coe] at small
  have size : rest.card = Fintype.card K - (hits s).card :=
    Finset.card_sdiff (subset_univ _)
  rwa [size] at small

theorem sum_bound {A : Type} (s : Finset A) (f g : A → Nat) (h : ∀ x ∈ s, f x ≤ g x) :
    ∑ x ∈ s, f x ≤ ∑ x ∈ s, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s ne ih =>
    rw [sum_insert ne,sum_insert ne]
    exact Nat.add_le_add (h x (mem_insert_self _ _))
      (ih (fun y hy => h y (mem_insert_of_mem hy)))

def manyHits (enc : (K → V) → S) (hits : S → Finset K) (d : Nat) :=
  univ.filter (fun x => d ≤ (hits (enc x)).card)

theorem many {enc : (K → V) → S} {hits : S → Finset K} {out : S → K → V}
    (correct : Sound enc hits out) (v : 0 < Fintype.card V) (d : Nat) :
    (manyHits enc hits d).card ≤ Fintype.card S * Fintype.card V ^ (Fintype.card K - d) := by
  let a := manyHits enc hits d
  let z := Fintype.card V ^ (Fintype.card K - d)
  let f := fun s => (a.filter (fun x => enc x = s)).card
  have bound : ∀ s ∈ (univ : Finset S), f s ≤ z := by
    intro s _
    by_cases h : d ≤ (hits s).card
    · have small : a.filter (fun x => enc x=s) ⊆ fiber enc s :=
        fun x hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
      exact Nat.le_trans (Finset.card_le_card small) (Nat.le_trans (compress correct s)
        (Nat.pow_le_pow_right v (by omega)))
    · have empty : a.filter (fun x => enc x=s) = ∅ := by
        ext x
        simp
        intro ha eq
        have above := (mem_filter.mp ha).2
        rw [eq] at above
        contradiction
      unfold f
      rw [empty,Finset.card_empty]
      exact Nat.zero_le _
  have le := sum_bound univ f (fun _ => z) bound
  unfold f at le
  rw [sum_card_fiberwise_eq_card_filter,sum_const,nsmul_eq_mul] at le
  simpa [a,z] using le

#print axioms compress
#print axioms many
end
end Ticket.External
