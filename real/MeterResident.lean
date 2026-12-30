import MeterExact

/-! Use the same implementable projected schedule for the stronger
current-version-only comparator. Only current prices can affect it. -/
namespace Ticket.LSM.Resident
open Machine Machine.Raw Continuum Dyadic Threshold Threshold.Balanced
noncomputable section

variable {k : Schema} {xs : List IDs} {p : Fees} {obs : Answers}

theorem scaled_observations (ok : Current.Observed k xs (scale α p) obs) :
    Close xs (scale α (price k xs p)) (Changing.masked k xs obs) := by
  intro i hi x hx
  by_cases live : Fresh k (arrived xs i) x
  · simpa [price,scale,Changing.masked,hx,live] using ok i hi x hx live
  · simp [price,scale,Changing.masked,live]

theorem measured (nn : Nonneg k xs p) (decay : Declines k xs p)
    (u : valid xs) (ord : LSM.Ordered k xs) (ok : Current.Observed k xs (scale α p) obs) :
    let out := Changing.plan k xs obs
    Holds k xs out ∧ ∀ cmp, Holds k xs cmp →
      invoice k xs p out ≤ (2+Real.sqrt 3)*invoice k xs p cmp := by
  have result := Measured.lsm (falling nn decay) (feasible nn) u ord (scaled_observations ok)
  have eq : Measured.response (some k) xs (Changing.masked k xs obs) =
      Changing.plan k xs obs := by
    have inner : Changing.masked k xs (Changing.masked k xs obs) = Changing.masked k xs obs := by
      funext i x
      unfold Changing.masked
      split <;> rfl
    rw [Measured.response,Changing.plan,Changing.plan,inner]
  rw [eq] at result
  obtain ⟨legal,comp⟩ := result
  refine ⟨⟨legal.1,?_⟩,?_⟩
  · intro i hi
    obtain ⟨_,nd,all⟩ := legal.2 i hi
    exact ⟨fun f hf => ⟨nd _ hf,fun x hx => (all x).mpr ⟨f,hf,hx⟩⟩,
      fun x hx _ => (all x).mp hx⟩
  · intro cmp hold
    have less := (comp _ (covers ord u hold)).trans (mul_le_mul_of_nonneg_left
      (real_transfer ord u nn hold)
      (show 0 ≤ factor by unfold factor; exact add_nonneg (by norm_num) (Real.sqrt_nonneg _)))
    have same := same_build k xs p [] (by rw [Nat.zero_add,legal.1])
      ((fixed_original (weight:=fun _ => 0)).mpr legal).2
    unfold Continuum.cost at less
    rw [same] at less
    exact less

#print axioms scaled_observations
#print axioms measured
end
end Ticket.LSM.Resident
