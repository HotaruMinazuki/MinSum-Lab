import Fractional

namespace Ticket.Machine.Raw.Fractional.Demo

def batches : List IDs := [[],[9],[],[3],[11],[],[]]

def charges (i x : Nat) : Fee :=
  if x = 9 then
    if i < 2 then ⟨3,2,by decide⟩ else ⟨1,3,by decide⟩
  else if x = 3 then ⟨17,5,by decide⟩
  else ⟨0,1,by decide⟩

theorem monotone : Decreasing batches charges := by
  intro x i j _ order _
  unfold charges
  by_cases nine : x = 9
  · rw [if_pos nine,if_pos nine]
    by_cases low : j < 2
    · rw [if_pos low,if_pos (show i < 2 by omega)]
      exact Nat.le_refl _
    · rw [if_neg low]
      by_cases past : i < 2
      · rw [if_pos past]
        decide
      · rw [if_neg past]
        exact Nat.le_refl _
  · rw [if_neg nine,if_neg nine]
    exact Nat.le_refl _

theorem distinct : valid batches := by unfold valid; decide

def grids := (List.range batches.length).map
  (fun i => resolution (batches.take (i+1)) charges)

theorem history : grids = [1,2,6,30,30,30,30] := by decide

theorem guarantee :
    Competitive batches (dynamic batches (numerator charges (resolution batches charges))
      (fall_units monotone (resolution_ok batches charges))) (resolution batches charges)
        (stream batches charges) :=
  five distinct monotone

#eval grids
#eval stream batches charges
#eval replay batches charges
#print axioms history
#print axioms guarantee
end Ticket.Machine.Raw.Fractional.Demo

