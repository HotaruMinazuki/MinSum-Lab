import TrimWhole

namespace Ticket.Threshold.Changing
open Machine Machine.Raw Dyadic
variable {xs : List IDs} {q : Nat} {w : Nat → Nat → Nat}

theorem suffix (pos : 0<q) (u : valid xs) (act : Active xs w) (fall : Falling xs w) (n : Nat) :
    Whole.Runs (output (fs (boundary xs w q n))) (xs.drop n) ((online xs w q).drop n) := by
  have len : (online xs w q).length=xs.length := Path.sample_length _ _ _ _
  suffices ∀ rem, xs.drop n=rem →
      Whole.Runs (output (fs (boundary xs w q n))) rem ((online xs w q).drop n) from this _ rfl
  intro rem
  induction rem generalizing n with
  | nil =>
    intro eq
    have endAt := congrArg List.length eq
    rw [List.length_drop,List.length_nil] at endAt
    rw [List.drop_eq_nil_of_le (show (online xs w q).length ≤ n by omega)]
    exact .nil _
  | cons b bs ih =>
    intro eq
    have size := congrArg List.length eq
    rw [List.length_drop,List.length_cons] at size
    have early : n<xs.length := by omega
    have step := interval pos u act fall early
    have right : n<(online xs w q).length := by omega
    rw [List.drop_eq_getElem_cons early] at eq
    obtain ⟨head,tail⟩ := List.cons.inj eq
    rw [List.drop_eq_getElem_cons right,← Path.view_get right,← boundary_view pos early]
    rw [Raw.get,List.getElem?_eq_getElem early,head] at step
    exact .cons step (ih (n+1) tail)

theorem intact (nz : 0<q) (u : valid xs) (act : Active xs w) (fall : Falling xs w) :
    Whole.Certified xs (online xs w q) := by
  have z := suffix nz u act fall 0
  rw [List.drop_zero,List.drop_zero,boundary,Nat.zero_mul] at z
  exact Whole.certify u z

theorem certified (u : valid xs) (obs : Answers) : Whole.Certified xs (meter xs obs) :=
  intact (den_pos _ _) u (active _ _) (posted_fall _ _)

#print axioms intact
#print axioms certified
end Ticket.Threshold.Changing

namespace Ticket.Threshold.Pieces
open Machine Machine.Raw Dyadic Changing

def shadows (k : LSM.Schema) (xs : List IDs) (obs : Answers) :=
  run none xs (masked k xs obs)

theorem shadow_eq {xs : List IDs} (k : LSM.Schema) (u : valid xs) (obs : Answers) :
    shadows k xs obs=meter xs (masked k xs obs) := by
  have e : visible xs (masked k xs obs) = masked k xs obs := by
    funext i x
    by_cases yes : x ∈ arrived xs i <;> simp [visible,masked,yes]
  rw [shadows,fixed_eq u,priced,e]

theorem aligned {xs : List IDs} {k : LSM.Schema} (ord : LSM.Ordered k xs)
    (u : valid xs) (obs : Answers) :
    LSM.Surface.Aligned k xs (shadows k xs obs) (run (some k) xs obs) := by
  rw [shadow_eq _ u,lsm_eq u]
  exact LSM.Surface.Aligned.projection ord u (certified u _)

theorem shadow_causal {xs ys : List IDs} {k l : LSM.Schema} {obs data : Answers} {n : Nat}
    (u : valid xs) (v : valid ys) (lh : n≤xs.length) (rh : n≤ys.length)
    (same : xs.take n=ys.take n) (keys : ∀ i, i<n → LSM.Match k l (arrived xs i))
    (seen : ∀ i, i<n → ∀ x ∈ arrived xs i, LSM.Fresh k (arrived xs i) x → obs i x=data i x) :
    (shadows k xs obs).take n=(shadows l ys data).take n := by
  rw [shadows,shadows,fixed_eq u,fixed_eq v]
  apply priced_causal u v lh rh same
  intro i hi x hx
  simp only [masked,← LSM.arrived_eq same hi,← LSM.fresh_eq (keys i hi) hx]
  split
  · rename_i yes
    exact seen i hi x hx yes.2
  · rfl

#print axioms aligned
#print axioms shadow_causal
end Ticket.Threshold.Pieces
