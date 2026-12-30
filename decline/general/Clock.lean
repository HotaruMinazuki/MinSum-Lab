import Std

/-!
All time, price, and integral coordinates below are integers in a common
unit. Rational finite paths use a sufficiently fine common denominator.
The selected parameters are kappa = 37/19, alpha = 127/735, h = 5/13.
Logical reservation and event identities are proved in REVIEW.md.
-/
namespace Residual

/-- At a stable instant one alarm is no later than the end minus h
times any already-mature prefix. -/
theorem alarm (deadline alarm finished prior : Nat)
    (scheduled : 13*alarm+5*finished = 13*deadline)
    (included : prior ≤ finished) :
    13*alarm+5*prior ≤ 13*deadline := by omega

/-- A skipped existing file and the premerge force a trigger at its
deadline if the segment still exists. -/
theorem first_skipped (d e prior skipped mature : Nat)
    (skipped_test : 13*d+5*(prior+skipped) ≥ 13*e)
    (still_here : prior+skipped ≤ mature) :
    13*d+5*mature ≥ 13*e := by omega

/-- If a segment ends after its chosen prefix's deadline, an alarm bounds
its duration. Otherwise the original premerge test already does so. -/
theorem segment (s finish latest e m T charge : Nat)
    (end_ok : s ≤ finish)
    (clock : 5*T+13*s=13*e)
    (test : 13*latest+5*m≤13*e)
    (after : latest ≤ finish → 13*finish+5*m≤13*e)
    (bill : charge ≤ m) :
    charge+2*(finish-s) ≤ T ∧ 5*m+13*(finish-s) ≤ 5*T := by
  by_cases h : latest ≤ finish
  · have := after h
    omega
  · omega

/-- The longest suffix screen that violates the inequality removes every
normal candidate in any shorter suffix. -/
theorem joint_screen (q before after price : Nat)
    (new_content : q≤price)
    (subset : after≤before)
    (either : 19*(q+before) ≤ 37*price ∨ after=0) :
    19*(q+after) ≤ 37*price := by omega

/-- After a zero-growth event one unit of virtual-file count can absorb
the reappearance of a separate archive. -/
theorem virtual_drop (n n' i i' : Nat)
    (archive : i'≤1)
    (account : n'<n ∨ (n'≤n ∧ i'=0) ∨ (n'=n ∧ i'=i)) :
    n'+i' ≤ n+i := by omega

/-- No post-birth positive timer occupies the comparator's archive slot
outside the grace period when all post-growth timers have retired. -/
theorem spare (birth purchase issue expiry grace now : Nat)
    (starts : birth≤purchase) (history : purchase≤issue)
    (retired_or_guard : birth≤issue → expiry≤grace ∨ expiry≤now)
    (late : grace≤now) : ¬ now<expiry := by omega

/-- Independent grouped payment uses subadditivity on a finite list of
prices without assigning linear prices to individual records. -/
def total : List Nat → Nat
  | [] => 0
  | x::xs => x + total xs

theorem group (xs : List (Nat × Nat)) (pair : ∀ x ∈ xs, x.1 ≤ x.2) :
    total (xs.map Prod.fst) ≤ total (xs.map Prod.snd) := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have h := pair x (by simp)
    have t := ih (by intro a ha; exact pair a (by simp [ha]))
    simp only [List.map_cons,total]
    omega

/-- A single actual appearance can support at most two purchases, even if
the records appear in both of those groups. -/
theorem two_marks (charge₁ charge₂ component : Nat)
    (one : charge₁ ≤ component) (two : charge₂ ≤ component) :
    charge₁+charge₂ ≤ 2*component := by omega

theorem conservation (W K C B₀ P B normal : Nat)
    (born : B₀≤B)
    (retired : normal+K≤W)
    (w : W+C≤B₀+P+normal)
    (cover : 37*P≤19*(K+C)) :
    K+C≤B₀+P ∧ 18*P≤19*B := by omega

theorem compare (W C P B B' R R' G grouped rent B₀ : Nat)
    (offline : B'≤2*B) (offread : R'≤R)
    (orders : W+C≤B₀+P+grouped+rent)
    (checks : 19*(B₀+grouped)≤37*B')
    (windows : 127*rent+735*G≤735*R') :
    2413*(W+C)+13965*G≤2413*P+9398*B+13965*R := by omega

theorem cost (W P V M₀ charged L ordinary bad G paid reads : Nat)
    (mass : 13*V + 5*M₀ ≤ 5*(W+P))
    (durations : 735*ordinary≤735*V+127*W)
    (segments : 3675*(charged+2*L)≤9555*V+1651*W+3675*M₀)
    (grace : 13*bad≤5*M₀)
    (bw : paid ≤ W+P+charged)
    (rr : reads ≤ ordinary+2*L+bad+G) :
    15925*(paid+reads) ≤ 47881*W+37975*P+15925*G := by omega

theorem strong (W C P B R G alg : Nat)
    (packets : 18*P≤19*B)
    (cmp : 2413*(W+C)+13965*G≤2413*P+9398*B+13965*R)
    (algfee : 15925*alg ≤ 47881*W+37975*P+15925*G) :
    209475*alg ≤ 3645058*(B+R) := by omega

theorem rounded : 3645058*1000 < 17401*209475 := by decide

#print axioms alarm
#print axioms first_skipped
#print axioms segment
#print axioms joint_screen
#print axioms virtual_drop
#print axioms spare
#print axioms group
#print axioms two_marks
#print axioms conservation
#print axioms compare
#print axioms cost
#print axioms strong
#print axioms rounded
end Residual
