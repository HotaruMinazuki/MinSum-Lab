import Precision
import RealFive

/-!
An effective second proof for arbitrary reals. The algorithm consumes
only approximate natural measurements and does not use Compact.output.
The proof works uniformly for every allowed sequence of last bits.
-/
namespace Ticket.Dyadic
open Machine Machine.Raw Continuum

/-- The response is executable in Lean. Real numbers occur only in the
input specification and the ratio theorem, never in this code. -/
def response (k : Mode) (xs : List IDs) (obs : Answers) : List Path.Frame :=
  match k with
  | none => plan xs obs
  | some s => physical s xs obs

theorem sum_le {α : Type} {xs : List α} {f : α → ℝ} {g : α → Nat} {q : Nat}
    (h : ∀ x ∈ xs, (q : ℝ) * f x ≤ (g x : ℝ)) :
    (q : ℝ) * (xs.map f).sum ≤ ((xs.map g).sum : Nat) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp h
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,mul_add]
    exact add_le_add head (ih tail)

theorem upper_build {xs : List IDs} {p : Fees} {obs : Answers} {s : Path.Input}
    (fall : Continuum.Falling xs p) (ok : Close xs p obs) (k : Mode)
    (born : s.born = birth xs) {i : Nat} (prev : Path.Frame) {cs : List Path.Frame}
    (stop : i+cs.length ≤ xs.length) (good : Path.OriginalFrom s i cs) :
    (den xs xs.length : ℝ) * buildFrom k p i prev cs ≤
      (buildFrom k (posted xs obs) i prev cs : Nat) := by
  induction cs generalizing i prev with
  | nil => simp [buildFrom]
  | cons c cs ih =>
    rw [List.length_cons] at stop
    have inside : i < xs.length := by omega
    obtain ⟨head,tail⟩ := good
    have sub := LSM.subset_frame born inside head
    rw [buildFrom,buildFrom,mul_add,Nat.cast_add]
    apply add_le_add _ (ih c (by omega) tail)
    apply sum_le
    intro f hf
    apply sum_le
    intro x hx
    have lower := (compare fall ok inside (sub f (Path.mem_new.mp hf).1 hx)).1
    cases k with
    | none => exact lower
    | some s =>
      simp only [bill]
      split
      · exact lower
      · simp

theorem protection {xs : List IDs} {p : Fees} {obs : Answers}
    (fall : Continuum.Falling xs p) (ok : Close xs p obs) (k : Mode)
    {cs : List Path.Frame} (good : Raw.Covers xs cs) :
    (den xs xs.length : ℝ) * Continuum.cost k p cs ≤
      (units k (posted xs obs) (den xs xs.length) cs : ℝ) := by
  have a := (fixed_original (weight:=fun _ => 0)).mpr good
  have wr := upper_build fall ok k rfl [] (by rw [Nat.zero_add,good.1]) a.2
  rw [Continuum.cost,units,mul_add,Nat.cast_add,Nat.cast_mul,mul_comm (Path.reads cs : ℝ)]
  exact add_le_add wr le_rfl

theorem grid_comparison {xs : List IDs} {p : Fees} {obs : Answers} (k : Mode)
    (fall : Continuum.Falling xs p) (u : valid xs) (ord : Continuum.Ordered k xs)
    (ok : Close xs p obs) :
    let q := den xs xs.length
    Raw.Covers xs (response k xs obs) ∧ ∀ cmp, Raw.Covers xs cmp →
      units k (posted xs obs) q (response k xs obs) ≤ 5*units k (approx q p) q cmp := by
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
    obtain ⟨good,bound⟩ := Fuse.rounded (den_pos xs xs.length) u hi lo gap (room xs q)
    simp only [response,plan_eq obs u]
    refine ⟨good,?_⟩
    intro cmp cover
    change units none a.price q _ ≤ 5 * units none b.price q cmp
    rw [additive,additive]
    exact bound cmp cover
  | some s =>
    obtain ⟨good,bound⟩ := Fuse.rounded_lsm (k:=s) (den_pos xs xs.length) u ord
      (posted_fall xs obs) (approx_falling fall q) gap (room xs q)
    simp only [response,physical_eq s obs u]
    refine ⟨good,?_⟩
    intro cmp cover
    rw [lsm,lsm]
    exact bound cmp cover

/-- Exact factor 5 with finite precision. The natural measurement may be
chosen adversarially anywhere within one last-place unit at each step. -/
theorem five {xs : List IDs} {p : Fees} {obs : Answers} (k : Mode)
    (fall : Continuum.Falling xs p) (nonneg : Nonnegative xs p)
    (u : valid xs) (ord : Continuum.Ordered k xs) (ok : Close xs p obs) :
    Continuum.Competitive k xs p (response k xs obs) := by
  obtain ⟨good,bound⟩ := grid_comparison k fall u ord ok
  refine ⟨good,?_⟩
  intro cmp cover
  have first := protection fall ok k good
  have middle := (Nat.cast_le (α:=ℝ)).mpr (bound cmp cover)
  rw [Nat.cast_mul,Nat.cast_ofNat] at middle
  have last := (approx_cost nonneg k (den xs xs.length) cover).1
  have scale : 0 < (den xs xs.length : ℝ) := Nat.cast_pos.mpr (den_pos _ _)
  apply le_of_mul_le_mul_left _ scale
  linarith only [first,middle,last]

theorem five_fixed {xs : List IDs} {w : Nat → ℝ} {obs : Answers}
    (nonneg : ∀ x, 0 ≤ w x) (u : valid xs) (ok : Close xs (fun _ => w) obs) :
    Continuum.Competitive none xs (fun _ => w) (plan xs obs) :=
  five none (fun _ _ _ => le_rfl) (fun _ _ x _ => nonneg x) u trivial ok

theorem five_decreasing {xs : List IDs} {p : Fees} {obs : Answers}
    (fall : Continuum.Falling xs p) (nonneg : Nonnegative xs p)
    (u : valid xs) (ok : Close xs p obs) :
    Continuum.Competitive none xs p (plan xs obs) :=
  five none fall nonneg u trivial ok

theorem five_lsm {s : LSM.Schema} {xs : List IDs} {p : Fees} {obs : Answers}
    (fall : Continuum.Falling xs p) (nonneg : Nonnegative xs p)
    (u : valid xs) (ord : LSM.Ordered s xs) (ok : Close xs p obs) :
    Continuum.Competitive (some s) xs p (physical s xs obs) :=
  five (some s) fall nonneg u ord ok

#print axioms Ticket.Dyadic.five
#print axioms Ticket.Dyadic.five_fixed
#print axioms Ticket.Dyadic.five_decreasing
#print axioms Ticket.Dyadic.five_lsm
end Ticket.Dyadic
