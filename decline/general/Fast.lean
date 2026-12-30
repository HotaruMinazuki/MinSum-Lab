import Std

/-!
Auxiliary inequalities for exact cycle detection. The elapsed-time
coordinates are scaled to integers in a common unit. The costs are
those of the files, including all retained clocks.
-/
namespace RenewalCycles

/-- Once every file other than the oldest was reissued, the distance
from the second deadline to the owner's deadline is α times all
remaining masses. Absence of a two-file premerge gives the inequality. -/
theorem first_two (first second total gap : Nat)
    (tail : 75*gap+14*(first+second)=14*total)
    (skipped : 10*(first+second)≥31*gap) :
    592*(first+second)≥217*total := by omega

/-- One or two appointments, involving at most three positive renewals,
remove at least the initial front pair's mass. -/
theorem block (first second releasedA releasedB : Nat)
    (cases :
       releasedA=first+second ∨
       (releasedA=first ∧ releasedB≥second) ∨
       (releasedA=second ∧ releasedB≥first)) :
    first+second≤releasedA+releasedB := by omega

theorem impossible (total u v w : Nat)
    (positive : 0<total)
    (a : 592*u≥217*total)
    (b : 592*v≥217*total)
    (c : 592*w≥217*total)
    (distinct : u+v+w≤total) : False := by omega

/-- A shift ending before all three upper bounds stays before those
bounds throughout the translated block. -/
theorem jump_safe (s e now deadline t alarm outsider dt : Nat)
    (time : s≤now) (clock : e≤deadline)
    (input : now+dt<t) (other : now+dt<alarm)
    (noAbsorption : deadline+dt<outsider) :
    s+dt<t ∧ s+dt<alarm ∧ e+dt<outsider := by omega

/-- A frozen overdue head is an exception to clock translation. -/
theorem overdue (d s v shift : Nat)
    (late : d≤s) (future : s≤v) :
    max (v+shift) d=max v d+shift := by omega

/-- The rank can only increase on fresh inputs. -/
theorem structural (remaining initial additions drops batches : Nat)
    (empty : initial=0)
    (change : remaining+drops≤initial+additions)
    (arrivals : additions≤3*batches) : drops≤3*batches := by omega

#print axioms first_two
#print axioms block
#print axioms impossible
#print axioms jump_safe
#print axioms overdue
#print axioms structural
end RenewalCycles
