import Std

/-!
Local facts for the non-R2 value oracle. Sets of records are represented
by predicates on natural numbers. No formal probability library is used.
-/
namespace HiddenSubset
open Classical

abbrev Records := Nat → Prop
def AnyMember (S : Records) := ∃ x, S x
def Union (S T : Records) : Records := fun x => S x ∨ T x
def Cheap (L H S : Records) : Prop :=
  (∃ x, S x ∧ ¬ L x) ∧ ∀ x, L x → (S x ↔ H x)

noncomputable def Price (M : Nat) (L H S : Records) : Nat :=
  if AnyMember S then (if Cheap L H S then 1 else M) else 0

theorem cheap_union {L H S T : Records} (hs : Cheap L H S) (ht : Cheap L H T) :
    Cheap L H (Union S T) := by
  obtain ⟨⟨x, hx, xl⟩, left⟩ := hs
  refine ⟨⟨x,Or.inl hx,xl⟩,?_⟩
  intro y hy
  exact ⟨fun z => Or.elim z (left y hy).mp (ht.2 y hy).mp,
         fun z => Or.inl ((left y hy).mpr z)⟩

theorem subadditive (M : Nat) (L H S T : Records) (positive : 1≤M) :
    Price M L H (Union S T) ≤ Price M L H S + Price M L H T := by
  by_cases h : AnyMember S
  · by_cases t : AnyMember T
    · have huv : AnyMember (Union S T) := by
        obtain ⟨x,hx⟩ := h
        exact ⟨x,Or.inl hx⟩
      by_cases cs : Cheap L H S
      · by_cases ct : Cheap L H T
        · simp [Price,h,t,huv,cs,ct,cheap_union cs ct]
        · simp only [Price,if_pos h,if_pos t,if_pos huv,if_pos cs,if_neg ct]
          split <;> omega
      · simp only [Price,if_pos h,if_pos t,if_pos huv,if_neg cs]
        split <;> split <;> omega
    · have eq : Union S T=S := by
        funext x
        apply propext
        exact ⟨fun z => Or.elim z id (fun tx => False.elim (t ⟨x,tx⟩)),Or.inl⟩
      rw [eq]
      omega
  · have eq : Union S T=T := by
      funext x
      apply propext
      exact ⟨fun z => Or.elim z (fun sx => False.elim (h ⟨x,sx⟩)) id,Or.inr⟩
    rw [eq]
    omega

theorem one_guess (L S H J : Records) (first : Cheap L H S)
    (second : Cheap L J S) (subH : ∀ x, H x → L x)
    (subJ : ∀ x, J x → L x) : H=J := by
  funext x
  apply propext
  by_cases old : L x
  · exact (first.2 x old).symm.trans (second.2 x old)
  · exact ⟨fun h => False.elim (old (subH x h)),fun j => False.elim (old (subJ x j))⟩

theorem suffix_failure (M : Nat) (L S H : Records)
    (high : 1<M) (cheap : Cheap L H S) (record : ∃ x,H x ∧ L x) :
    Price M L H S < Price M L H (fun y => S y ∧ ¬L y) := by
  obtain ⟨x,hx,old⟩ := record
  have hS : AnyMember S := ⟨x,(cheap.2 x old).mpr hx⟩
  have hT : AnyMember (fun y => S y ∧ ¬L y) := cheap.1
  have notCheap : ¬ Cheap L H (fun y => S y ∧ ¬L y) := by
    intro bad
    exact ((bad.2 x old).mpr hx).2 old
  simp [Price,hS,hT,cheap,notCheap,high]

theorem offline_step (M writes reads : Nat) (high : 2≤M)
    (purchase : 1≤writes)
    (choice : 2≤reads ∨ (reads=1 ∧ M≤writes)) : 3≤writes+reads := by omega

def rankSum : Nat → Nat
  | 0 => 0
  | k+1 => rankSum k+k+1

theorem twice (d : Nat) : 2*rankSum d=d*(d+1) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [rankSum,Nat.succ_eq_add_one,Nat.add_mul,Nat.mul_add,Nat.mul_one,
      Nat.one_mul] at *
    omega

theorem test_sum (d z : Nat) :
    (d+z)*d ≤ 2*(rankSum d+z*d) := by
  have bound := twice d
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one] at *
  omega

theorem probe_sum (d z queries failed : Nat)
    (account : rankSum d+z*d≤queries+failed+d) :
    (d+z)*d≤2*(queries+failed+d) := by
  have h := test_sum d z
  omega

#print axioms cheap_union
#print axioms subadditive
#print axioms one_guess
#print axioms suffix_failure
#print axioms offline_step
#print axioms twice
#print axioms test_sum
#print axioms probe_sum
end HiddenSubset

