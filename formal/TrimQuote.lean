import TrimRounded

/-! The physical simulation can ask for prices only on current versions.
Unused observations are replaced by zero. The positive remaining value
of a superseded version is at most one unit on the local grid. -/
namespace Ticket.Threshold.Changing
open Machine Machine.Raw Dyadic

variable {xs : List IDs} {k : LSM.Schema} {obs data : Answers} {i x : Nat}
  {r : Nat → Nat → Nat} {cs : List Path.Frame}

theorem history (hx : x ∈ arrived xs i)
    (agree : ∀ j, j≤i → x ∈ arrived xs j → obs j x=data j x) :
    Dyadic.clip xs obs i x=Dyadic.clip xs data i x := by
  induction i with
  | zero => exact congrArg Nat.succ (agree _ (Nat.le_refl _) hx)
  | succ i ih =>
    rw [Dyadic.clip,Dyadic.clip,agree _ (Nat.le_refl _) hx]
    split
    · rename_i earlier
      rw [ih earlier (fun j hj => agree j (by omega))]
    · rfl

theorem paid_visible (obs : Answers) (hx : x ∈ arrived xs i) :
    posted xs (visible xs obs) i x = posted xs obs i x := by
  have eq : Dyadic.clip xs (visible xs obs) i x=Dyadic.clip xs obs i x :=
    history hx (fun j _ hj => if_pos hj)
  exact congrArg (·*(den xs xs.length/den xs i)) eq

theorem paid_current (obs : Answers) (hx : x ∈ arrived xs i)
    (live : LSM.Fresh k (arrived xs i) x) :
    posted xs (masked k xs obs) i x = posted xs obs i x := by
  have eq : Dyadic.clip xs (masked k xs obs) i x=Dyadic.clip xs obs i x :=
    history hx (fun j le hj => if_pos ⟨hj,LSM.earlier (LSM.grow le) live⟩)
  exact congrArg (·*(den xs xs.length/den xs i)) eq

theorem paid_old (obs : Answers) (stale : ¬ LSM.Fresh k (arrived xs i) x) :
    posted xs (masked k xs obs) i x ≤ error xs (den xs xs.length) i := by
  have le := clipped xs (masked k xs obs) i x
  simp only [masked,stale,and_false,if_false] at le
  exact Nat.mul_le_mul_right _ (Nat.le_trans le (by decide))

theorem mono_from {p d : Path.Input} (born : p.born=birth xs)
    (less : ∀ i, i<xs.length → ∀ x ∈ arrived xs i, p.price i x ≤ d.price i x)
    (prev : Path.Frame) (stop : i+cs.length≤xs.length) (ok : Path.OriginalFrom p i cs) :
    Path.buildFrom p i prev cs ≤ Path.buildFrom d i prev cs := by
  induction cs generalizing i prev with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    rw [List.length_cons] at stop
    obtain ⟨head,tail⟩ := ok
    have hi : i<xs.length := by omega
    have sub := LSM.subset_frame born hi head
    rw [Path.buildFrom,Path.buildFrom]
    apply Nat.add_le_add _ (ih c (by omega) tail)
    exact total_mono (fun f hf => total_mono
      (fun x hx => less i hi x (sub f (Path.mem_new.mp hf).1 hx)))

theorem mono {p d : Nat → Nat → Nat} (fall : Falling xs p) (down : Falling xs d)
    (less : ∀ i, i<xs.length → ∀ x ∈ arrived xs i, p i x ≤ d i x) (ok : Raw.Covers xs cs) :
    Path.build (dynamic xs p fall) cs ≤ Path.build (dynamic xs d down) cs :=
  mono_from rfl less [] (by rw [Nat.zero_add,ok.1]; omega) (dynamic_original.mpr ok).2

theorem meter_bound (u : valid xs) (low : Falling xs r)
    (step : ∀ i, i<xs.length → ∀ x ∈ arrived xs i,
      posted xs obs i x ≤ r i x + error xs (den xs xs.length) i) (ok : Raw.Covers xs cs) :
    let q := den xs xs.length
    let d := dynamic xs (posted xs obs) (posted_fall xs obs)
    let b := Path.build (dynamic xs r low) cs
    score d q (priced xs obs) ≤ 4*b+3*(Path.reads cs*q) ∧
    Path.build d (priced xs obs) ≤ 3*b+2*(Path.reads cs*q) := by
  let o := visible xs obs
  have good := meter_covers u o
  have less := mono (posted_fall xs obs) (posted_fall xs o)
    (fun i _ x hx => Nat.le_of_eq (paid_visible obs hx).symm) good
  have fee := dynamic_round (den_pos xs xs.length) u (active xs o) (posted_fall xs o) low
    (fun i hi x hx => (paid_visible obs hx).symm ▸ step i hi x hx) (room xs _) ok
  dsimp only [score]
  change score _ _ (meter xs o) ≤ _ ∧ Path.build _ (meter xs o) ≤ _ at fee
  unfold score at fee
  unfold priced
  unfold o at *
  omega

theorem plan_bound (ord : LSM.Ordered k xs) (u : valid xs) (low : Falling xs r)
    (step : ∀ i, i<xs.length → ∀ x ∈ arrived xs i,
      posted xs obs i x ≤ r i x + error xs (den xs xs.length) i) (ok : Raw.Covers xs cs) :
    let q := den xs xs.length
    let b := LSM.buildFrom k r 0 [] cs
    Raw.Covers xs (plan k xs obs) ∧
    LSM.score k (posted xs obs) q (plan k xs obs) ≤ 4*b+3*(Path.reads cs*q) ∧
    LSM.buildFrom k (posted xs obs) 0 [] (plan k xs obs) ≤ 3*b+2*(Path.reads cs*q) := by
  let o := masked k xs obs
  have good := meter_covers u o
  have less := mono (LSM.dropping k (posted_fall xs obs)) (posted_fall xs o) (by
    intro i _ x hx
    unfold LSM.down LSM.charge
    split
    · exact Nat.le_of_eq (paid_current obs hx (by assumption)).symm
    · exact Nat.zero_le _) good
  have gap : ∀ i, i<xs.length → ∀ x ∈ arrived xs i,
      posted xs o i x ≤ LSM.down k xs r i x + error xs (den xs xs.length) i := by
    intro i hi x hx
    unfold LSM.down LSM.charge
    split
    · rw [show posted xs o i x=posted xs obs i x from paid_current obs hx (by assumption)]
      exact step i hi x hx
    · rw [Nat.zero_add]
      exact paid_old obs (by assumption)
  have fee := dynamic_round (den_pos xs xs.length) u (active xs o) (posted_fall xs o)
    (LSM.dropping k low) gap (room xs _) ok
  obtain ⟨legal,build,read⟩ := LSM.projection ord u (posted_fall xs obs) good
  have small := LSM.comparison (k:=k) low ok
  have rent := Nat.mul_le_mul_right (den xs xs.length) read
  refine ⟨legal,?_⟩
  change score _ _ (meter xs o) ≤ _ ∧ Path.build _ (meter xs o) ≤ _ at fee
  unfold score at fee
  unfold plan LSM.score
  unfold o at *
  omega

#print axioms paid_current
#print axioms meter_bound
#print axioms plan_bound
end Ticket.Threshold.Changing
