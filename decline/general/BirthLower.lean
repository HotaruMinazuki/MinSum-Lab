import Std

/-! R1/R2/R3 checks for the exceptional-current-universe construction in TWO.md. -/
namespace BirthLower
open Classical

variable {ι : Type}
abbrev Records (ι : Type) := ι → Prop
def Full (S : Records ι) := ∀ x, S x
def Join (S T : Records ι) : Records ι := fun x => S x ∨ T x

noncomputable def Normal (M : Nat) (anchor : ι) (S : Records ι) :=
  if S anchor then M else 0

noncomputable def Spike (M X : Nat) (anchor latest : ι) (S : Records ι) :=
  if Full S then 0 else if S latest then X else Normal M anchor S

theorem normal_R1 (M : Nat) (anchor : ι) (S T : Records ι) :
    Normal M anchor (Join S T) ≤ Normal M anchor S + Normal M anchor T := by
  by_cases h : S anchor <;> by_cases g : T anchor <;>
    simp [Normal, Join, h, g]

theorem normal_R2 (M : Nat) (anchor : ι) (S T : Records ι)
    (subset : ∀ x, T x → S x) : Normal M anchor T ≤ Normal M anchor S := by
  by_cases h : T anchor
  · simp [Normal,h,subset anchor h]
  · simp [Normal,h]

theorem spike_R1 (M X : Nat) (anchor latest : ι) (S T : Records ι) :
    Spike M X anchor latest (Join S T) ≤ Spike M X anchor latest S +
      Spike M X anchor latest T := by
  by_cases all : Full (Join S T)
  · simp [Spike,all]
  have left : ¬Full S := fun h => all (fun x => Or.inl (h x))
  have right : ¬Full T := fun h => all (fun x => Or.inr (h x))
  have normal := normal_R1 M anchor S T
  simp only [Spike,if_neg all,if_neg left,if_neg right]
  by_cases h : S latest <;> by_cases g : T latest <;>
    simp [Join,h,g] at * <;> omega

theorem spike_R2 (M X : Nat) (anchor latest : ι) (S T : Records ι)
    (proper : ¬Full S) (subset : ∀ x,T x → S x) (price : M≤X) :
    Spike M X anchor latest T ≤ Spike M X anchor latest S := by
  have small : ¬Full T := fun h => proper (fun x => subset x (h x))
  simp only [Spike,if_neg proper,if_neg small]
  by_cases h : T latest
  · simp [h,subset latest h]
  · by_cases g : S latest
    · simp [h,g,Normal]
      split <;> omega
    · simp only [if_neg h,if_neg g]
      exact normal_R2 M anchor S T subset

theorem same_old (M X : Nat) (anchor latest : ι) (S : Records ι)
    (old : ¬S latest) :
    Spike M X anchor latest S = Normal M anchor S := by
  have proper : ¬Full S := fun h => old (h latest)
  simp [Spike,old,proper]

theorem proper_bill (M X : Nat) (anchor latest : ι) (S : Records ι)
    (new : S latest) (proper : ¬Full S) :
    Spike M X anchor latest S=X := by simp [Spike,new,proper]

theorem free_universe (M X : Nat) (anchor latest : ι) :
    Spike M X anchor latest (fun _ => True)=0 := by simp [Spike,Full]

theorem zeroStepAccounting (m M q emptySteps cost : Nat)
    (covered : m≤q+emptySteps) (paid : M*emptySteps≤cost) :
    M*m≤M*q+cost := by
  have h := Nat.mul_le_mul_left M covered
  rw [Nat.mul_add] at h
  omega

#print axioms normal_R1
#print axioms normal_R2
#print axioms spike_R1
#print axioms spike_R2
#print axioms same_old
#print axioms proper_bill
#print axioms free_universe
#print axioms zeroStepAccounting
end BirthLower
