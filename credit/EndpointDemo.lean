import Endpoint

namespace Ticket.Machine.Raw.Demo

def a : List IDs := [[9], [], [5,3], [], [7], []]
def b : List IDs := [[9], [], [5,3], [], [13], [21], []]
def left (_ x : Nat) := if x = 9 then 0 else if x = 3 then 5 else 9
def right (i x : Nat) := if x = 7 then 1 else if i < 4 then left i x else 0

theorem fallL : Falling a left := by
  intro x i j hx ij inside
  exact Nat.le_refl _

theorem fallR : Falling b right := by
  intro x i j hx ij inside
  unfold right
  by_cases seven : x=7
  · simp [seven]
  rw [if_neg seven,if_neg seven]
  by_cases past : j < 4
  · rw [if_pos past,if_pos (show i < 4 by omega)]
    exact Nat.le_refl _
  · rw [if_neg past]
    exact Nat.zero_le _

def runA := online (dynamic a left fallL) (get a) 3 (by decide)
def runB := online (dynamic b right fallR) (get b) 3 (by decide)

theorem first_four : runA.take 4 = runB.take 4 := by
  apply dynamic_endpoint _ (by unfold valid; decide) (by decide) (by decide) (by decide)
  intro i hi x hx
  have notSeven : x ≠ 7 := by
    intro same
    subst x
    have present := (in_universe (ins:=a) (i:=i) (Nat.lt_of_lt_of_le hi (by decide))).mp hx
    have later : birth a 7 = 4 := by decide
    omega
  simp only [right,if_neg notSeven,if_pos hi]

theorem values : runA.take 2 = [[[9]], [[9]]] := by decide

#eval runA
#eval runB
#print axioms first_four
#print axioms values
end Ticket.Machine.Raw.Demo

