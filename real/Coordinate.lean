import Algorithm
import Split

/-! Separate read and write bounds for real inputs with noisy observations.
A denominator-free corollary compares the read coordinate to any integer
upper bound on the full comparator bill, with no additive loss. -/
namespace Ticket.Dyadic
open Machine Machine.Raw Continuum

theorem separate_grid {xs : List IDs} {p : Fees} {obs : Answers} (k : Mode)
    (fall : Continuum.Falling xs p) (u : valid xs) (ord : Continuum.Ordered k xs)
    (ok : Close xs p obs) {cmp : List Path.Frame} (cover : Raw.Covers xs cmp) :
    let q := den xs xs.length
    let budget := units k (approx q p) q cmp + Fuse.debit xs (error xs q) 0 xs.length
    buildFrom k (posted xs obs) 0 [] (response k xs obs) ≤ 4*budget ∧
    Path.reads (response k xs obs)*q ≤ budget := by
  let q := den xs xs.length
  have gap : ∀ i, i < xs.length → ∀ x ∈ arrived xs i,
      posted xs obs i x ≤ approx q p i x + error xs q i :=
    fun _ hi _ hx => (compare fall ok hi hx).2
  cases k with
  | none =>
    have hi : Raw.Falling xs (posted xs obs) := posted_fall xs obs
    have lo : Raw.Falling xs (approx q p) := approx_falling fall q
    let a := dynamic xs (posted xs obs) hi
    let b := dynamic xs (approx q p) lo
    simp only [response,plan_eq obs u]
    change buildFrom none a.price 0 [] _ ≤ 4*(units none b.price q cmp + _) ∧
      _ ≤ units none b.price q cmp + _
    rw [additive_from,additive]
    exact Split.rounded (den_pos xs xs.length) u hi lo gap cover
  | some s =>
    simp only [response,physical_eq s obs u]
    rw [lsm_from,lsm]
    exact Split.rounded_lsm (den_pos xs xs.length) u ord
      (posted_fall xs obs) (approx_falling fall q) gap cover

theorem coordinates {xs : List IDs} {p : Fees} {obs : Answers} (k : Mode)
    (fall : Continuum.Falling xs p) (nonneg : Nonnegative xs p)
    (u : valid xs) (ord : Continuum.Ordered k xs) (ok : Close xs p obs)
    {cmp : List Path.Frame} (cover : Raw.Covers xs cmp) :
    let cs := response k xs obs
    5 * buildFrom k p 0 [] cs ≤ 20 * Continuum.cost k p cmp + 4 ∧
    5 * (Path.reads cs : ℝ) ≤ 5 * Continuum.cost k p cmp + 1 := by
  let q := den xs xs.length
  have good := (grid_comparison k fall u ord ok).1
  have a := (fixed_original (weight:=fun _ => 0)).mpr good
  have wr := upper_build fall ok k rfl [] (by rw [Nat.zero_add,good.1]) a.2
  obtain ⟨paid,count⟩ := separate_grid k fall u ord ok cover
  have side : 5*Fuse.debit xs (error xs q) 0 xs.length ≤ q := room xs q
  have sep := (Nat.cast_le (α:=ℝ)).mpr side
  have first := (Nat.cast_le (α:=ℝ)).mpr paid
  have second := (Nat.cast_le (α:=ℝ)).mpr count
  simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add] at sep first second
  have last := (approx_cost nonneg k q cover).1
  have scale : 0 < (q : ℝ) := Nat.cast_pos.mpr (den_pos _ _)
  dsimp only [q] at last scale sep
  constructor
  · apply le_of_mul_le_mul_left _ scale
    linarith only [wr,first,last,sep]
  · apply le_of_mul_le_mul_left _ scale
    linarith only [second,last,sep]

theorem integer_read {xs : List IDs} {p : Fees} {obs : Answers} (k : Mode)
    (fall : Continuum.Falling xs p) (nonneg : Nonnegative xs p)
    (u : valid xs) (ord : Continuum.Ordered k xs) (ok : Close xs p obs)
    {cmp : List Path.Frame} (cover : Raw.Covers xs cmp)
    {z : Nat} (budget : Continuum.cost k p cmp ≤ (z : ℝ)) :
    Path.reads (response k xs obs) ≤ z := by
  have count := (coordinates k fall nonneg u ord ok cover).2
  by_contra h
  have bad := (Nat.cast_le (α:=ℝ)).mpr (Nat.lt_of_not_ge h)
  rw [Nat.cast_succ] at bad
  linarith only [bad,budget,count]

#print axioms Ticket.Dyadic.separate_grid
#print axioms Ticket.Dyadic.coordinates
#print axioms Ticket.Dyadic.integer_read
end Ticket.Dyadic
