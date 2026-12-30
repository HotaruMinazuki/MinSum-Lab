import Balance
import TrimQuote
import Effective

/-! Exact real bounds using only finite precision. The precision
increases with the observed prefix, including in the fixed-price case.
The proof does not assume that a noisy answer is consistent with an
earlier choice of the last bit. -/
namespace Ticket.Threshold.Measured
open Machine Machine.Raw Continuum Dyadic

def response (k : Mode) (xs : List IDs) (obs : Answers) :=
  match k with
  | none => Changing.priced xs obs
  | some s => Changing.plan s xs obs

variable {k l : Mode} {xs ys : List IDs} {p r : Fees} {obs data : Answers} {n : Nat}

theorem causal (u : valid xs) (v : valid ys)
    (lh : n≤xs.length) (rh : n≤ys.length) (same : xs.take n=ys.take n)
    (keys : ∀ i, i<n → Match k l (arrived xs i))
    (seen : ∀ i, i<n → ∀ x ∈ arrived xs i, obs i x=data i x) :
    (response k xs obs).take n=(response l ys data).take n := by
  cases k <;> cases l
  · exact Changing.priced_causal u v lh rh same seen
  · cases n with
    | zero => rfl
    | succ n => exact False.elim (keys 0 (Nat.zero_lt_succ n))
  · cases n with
    | zero => rfl
    | succ n => exact False.elim (keys 0 (Nat.zero_lt_succ n))
  · exact Changing.plan_causal u v lh rh same keys (fun i hi x hx _ => seen i hi x hx)

noncomputable section

theorem fixed_grid {w : Nat → ℝ}
    (nn : Nonnegative xs (fun _ => w)) (u : valid xs) (ok : Close xs (fun _ => w) obs) :
    let q := den xs xs.length
    let out := response none xs obs
    Raw.Covers xs out ∧ ∀ cmp, Raw.Covers xs cmp →
      units none (posted xs obs) q out ≤ 3 * units none (approx q (fun _ => w)) q cmp ∧
      buildFrom none (posted xs obs) 0 [] out ≤ 2 * units none (approx q (fun _ => w)) q cmp := by
  let q := den xs xs.length
  let o := Changing.visible xs obs
  let f := approx q (fun _ => w) 0
  have good := Changing.meter_covers u o
  refine ⟨good,?_⟩
  intro cmp cover
  have gap : ∀ i, i<xs.length → ∀ x ∈ arrived xs i,
      f x ≤ posted xs o i x ∧ posted xs o i x ≤ f x + error xs q i := by
    intro i hi x hx
    have a := Dyadic.compare (p:=fun _ => w) (fun _ _ _ => le_rfl) ok hi hx
    rw [show posted xs o i x = posted xs obs i x from Changing.paid_visible obs hx]
    have lo := Nat.floor_le (mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) (nn i hi x hx))
    exact ⟨Nat.cast_le.mp (lo.trans a.1),a.2⟩
  have limit := Changing.fixed_round (den_pos xs xs.length) u (Changing.active _ _)
    (posted_fall _ _) gap (room xs q) cover
  have less := Changing.mono (posted_fall xs obs) (posted_fall xs o)
    (fun i _ x hx => Nat.le_of_eq (Changing.paid_visible obs hx).symm) good
  let d := dynamic xs (posted xs obs) (posted_fall xs obs)
  change units none d.price q (Changing.meter xs o) ≤ 3 * units none (fixed xs f).price q cmp ∧
    buildFrom none d.price 0 [] (Changing.meter xs o) ≤ 2 * units none (fixed xs f).price q cmp
  rw [additive,additive,additive_from]
  exact ⟨(Nat.add_le_add less (Nat.le_refl _)).trans limit.1,less.trans limit.2⟩

theorem fixed_three {w : Nat → ℝ}
    (nn : ∀ x ∈ xs.flatten, 0 ≤ w x) (u : valid xs) (ok : Close xs (fun _ => w) obs) :
    let out := response none xs obs
    Raw.Covers xs out ∧ ∀ cmp, Raw.Covers xs cmp →
      Continuum.cost none (fun _ => w) out ≤ 3 * Continuum.cost none (fun _ => w) cmp ∧
      buildFrom none (fun _ => w) 0 [] out ≤ 2 * Continuum.cost none (fun _ => w) cmp := by
  have nonneg : Nonnegative xs (fun _ => w) := fun i _ x hx => nn x (LSM.arrived_sub xs i hx)
  obtain ⟨good,all⟩ := fixed_grid nonneg u ok
  refine ⟨good,?_⟩
  intro cmp cover
  obtain ⟨bill,written⟩ := all cmp cover
  have middle := (Nat.cast_le (α:=ℝ)).mpr bill
  have mat := (Nat.cast_le (α:=ℝ)).mpr written
  rw [Nat.cast_mul,Nat.cast_ofNat] at middle mat
  have first := protection (p:=fun _ => w) (fun _ _ _ => le_rfl) ok none good
  have a := (fixed_original (weight:=fun _ => 0)).mpr good
  have start := upper_build (p:=fun _ => w) (fun _ _ _ => le_rfl) ok none rfl []
    (by rw [Nat.zero_add,good.1]) a.2
  have last := (approx_cost nonneg none (den xs xs.length) cover).1
  have pos : 0 < (den xs xs.length : ℝ) := Nat.cast_pos.mpr (den_pos _ _)
  constructor
  · apply le_of_mul_le_mul_left _ pos
    linarith only [first,middle,last]
  · apply le_of_mul_le_mul_left _ pos
    linarith only [start,mat,last]

theorem grid (fall : Continuum.Falling xs p) (u : valid xs) (ord : Continuum.Ordered k xs)
    (ok : Close xs p obs) :
    let q := den xs xs.length
    let out := response k xs obs
    Raw.Covers xs out ∧ ∀ cmp, Raw.Covers xs cmp →
      units k (posted xs obs) q out ≤ 4*Balanced.B k p q cmp + 3*(Path.reads cmp*q) ∧
      buildFrom k (posted xs obs) 0 [] out ≤ 3*Balanced.B k p q cmp + 2*(Path.reads cmp*q) := by
  let q := den xs xs.length
  have gap : ∀ i, i<xs.length → ∀ x ∈ arrived xs i,
      posted xs obs i x ≤ approx q p i x + error xs q i :=
    fun _ hi _ hx => (Dyadic.compare fall ok hi hx).2
  have low : Raw.Falling xs (approx q p) := approx_falling fall q
  cases k with
  | none =>
    refine ⟨Changing.meter_covers u _,?_⟩
    intro cmp cover
    let a := dynamic xs (posted xs obs) (posted_fall xs obs)
    let b := dynamic xs (approx q p) low
    have eq (cs) : Balanced.B none p (den xs xs.length) cs = Path.build b cs := additive_from b 0 [] cs
    simp only [response,eq]
    change units none a.price q _ ≤ _ ∧ buildFrom none a.price 0 [] _ ≤ _
    rw [additive,additive_from]
    exact Changing.meter_bound u low gap cover
  | some s =>
    have covers := Changing.meter_covers u (Changing.masked s xs obs)
    refine ⟨(LSM.projection (k:=s) ord u (posted_fall xs obs) covers).1,?_⟩
    intro cmp cover
    simp only [response,Balanced.B,lsm,lsm_from]
    exact (Changing.plan_bound (k:=s) ord u low gap cover).2

#print axioms causal
#print axioms fixed_grid
#print axioms fixed_three
#print axioms grid
end
end Ticket.Threshold.Measured
