import Compact
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
The real-valued model. No floating point or extra order postulates.
For a fixed finite cover path, flooring each item at scale q loses at
most one numerator unit per written version. The path may overlap.
-/
namespace Ticket.Continuum
open Machine Machine.Raw
noncomputable section

abbrev Mode := Option LSM.Schema
abbrev Fees := Nat → Nat → ℝ

def Nonnegative (xs : List IDs) (p : Fees) :=
  ∀ i, i < xs.length → ∀ x ∈ arrived xs i, 0 ≤ p i x

def Falling (xs : List IDs) (p : Fees) :=
  ∀ {x i j}, x ∈ arrived xs i → i ≤ j → j < xs.length → p j x ≤ p i x

/-- Additive pricing when k is none, file-local latest version otherwise. -/
def bill {R : Type} [Zero R] (k : Mode) (p : Nat → Nat → R) (i : Nat) (f : IDs) (x : Nat) : R :=
  match k with
  | none => p i x
  | some s => if LSM.Fresh s f x then p i x else 0

def buildFrom {R : Type} [AddMonoid R] (k : Mode) (p : Nat → Nat → R)
    (i : Nat) (prev : Path.Frame) : List Path.Frame → R
  | [] => 0
  | c::cs =>
    ((Path.New prev c).map fun f => (f.map (bill k p i f)).sum).sum +
      buildFrom k p (i+1) c cs

def cost (k : Mode) (p : Fees) (cs : List Path.Frame) :=
  buildFrom k p 0 [] cs + (Path.reads cs : ℝ)

def units (k : Mode) (p : Nat → Nat → Nat) (q : Nat) (cs : List Path.Frame) :=
  buildFrom k p 0 [] cs + Path.reads cs*q

def entries (i : Nat) (prev : Path.Frame) : List Path.Frame → Nat
  | [] => 0
  | c::cs => ((Path.New prev c).map List.length).sum + entries (i+1) c cs

def approx (q : Nat) (p : Fees) (i x : Nat) := ⌊(q : ℝ) * p i x⌋₊

theorem approx_falling {xs : List IDs} {p : Fees} (h : Falling xs p) (q : Nat) :
    Raw.Falling xs (approx q p) := by
  intro x i j here le lt
  exact Nat.floor_mono (mul_le_mul_of_nonneg_left (h here le lt) (Nat.cast_nonneg q))

theorem additive_from (p : Path.Input) (i : Nat) (prev : Path.Frame) (cs : List Path.Frame) :
    buildFrom none p.price i prev cs = Path.buildFrom p i prev cs := by
  induction cs generalizing i prev with
  | nil => rfl
  | cons c cs ih =>
    rw [buildFrom,Path.buildFrom,ih]
    rfl

theorem additive (p : Path.Input) (q : Nat) (cs : List Path.Frame) :
    units none p.price q cs = Raw.score p q cs := by
  unfold units Raw.score Path.build
  rw [additive_from]

theorem lsm_from (s : LSM.Schema) (p : Nat → Nat → Nat) (i : Nat)
    (prev : Path.Frame) (cs : List Path.Frame) :
    buildFrom (some s) p i prev cs = LSM.buildFrom s p i prev cs := by
  induction cs generalizing i prev with
  | nil => rfl
  | cons c cs ih =>
    rw [buildFrom,LSM.buildFrom,ih]
    rfl

theorem lsm (s : LSM.Schema) (p : Nat → Nat → Nat) (q : Nat) (cs : List Path.Frame) :
    units (some s) p q cs = LSM.score s p q cs := by
  unfold units LSM.score
  rw [lsm_from]

def Gap (q a : Nat) (b : ℝ) (e : Nat) :=
  (a : ℝ) ≤ (q : ℝ)*b ∧ (q : ℝ)*b ≤ (a : ℝ)+e

theorem Gap.zero (q : Nat) : Gap q 0 0 0 := by simp [Gap]

theorem Gap.add {q a c e f : Nat} {b d : ℝ} (x : Gap q a b e) (y : Gap q c d f) :
    Gap q (a+c) (b+d) (e+f) := by
  unfold Gap
  rw [Nat.cast_add,Nat.cast_add,mul_add]
  refine ⟨add_le_add x.1 y.1,?_⟩
  exact (add_le_add x.2 y.2).trans_eq (add_add_add_comm _ _ _ _)

theorem Gap.sum {α : Type} {q : Nat} {f : α → Nat} {g : α → ℝ} {e : α → Nat}
    {xs : List α} (h : ∀ x ∈ xs, Gap q (f x) (g x) (e x)) :
    Gap q (xs.map f).sum (xs.map g).sum (xs.map e).sum := by
  induction xs with
  | nil => exact Gap.zero _
  | cons x xs ih =>
    obtain ⟨first,later⟩ := List.forall_mem_cons.mp h
    simp only [List.map_cons,List.sum_cons]
    exact first.add (ih later)

theorem entry_gap (k : Mode) (p : Fees) (i : Nat) (f : IDs) (x q : Nat)
    (pos : 0 ≤ p i x) :
    Gap q (bill k (approx q p) i f x) (bill k p i f x) 1 := by
  have unit : Gap q (approx q p i x) (p i x) 1 := by
    refine ⟨Nat.floor_le (mul_nonneg (Nat.cast_nonneg q) pos),?_⟩
    rw [Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  cases k with
  | none => exact unit
  | some s =>
    simp only [bill]
    split
    · exact unit
    · simp [Gap]

theorem file_gap (k : Mode) (p : Fees) (i : Nat) (f : IDs) (q : Nat)
    (nonneg : ∀ x ∈ f, 0 ≤ p i x) :
    Gap q (f.map (bill k (approx q p) i f)).sum (f.map (bill k p i f)).sum f.length := by
  rw [← Compact.one_total f]
  exact Gap.sum (e:=fun _ => 1) (fun x hx => entry_gap k p i f x q (nonneg x hx))

theorem build_gap {xs : List IDs} {p : Fees} {s : Path.Input}
    (nonneg : Nonnegative xs p) (k : Mode) (q : Nat) (born : s.born = birth xs)
    {i : Nat} (prev : Path.Frame) {cs : List Path.Frame} (stop : i+cs.length ≤ xs.length)
    (good : Path.OriginalFrom s i cs) :
    Gap q (buildFrom k (approx q p) i prev cs) (buildFrom k p i prev cs)
      (entries i prev cs) := by
  induction cs generalizing i prev with
  | nil => exact Gap.zero _
  | cons c cs ih =>
    rw [List.length_cons] at stop
    have inside : i < xs.length := by omega
    obtain ⟨head,tail⟩ := good
    have sub := LSM.subset_frame born inside head
    rw [buildFrom,buildFrom,entries]
    apply Gap.add _ (ih c (by omega) tail)
    apply Gap.sum
    intro f hf
    exact file_gap k p i f q (fun x hx => nonneg i inside x (sub f (Path.mem_new.mp hf).1 hx))

theorem approx_cost {xs : List IDs} {p : Fees} (nonneg : Nonnegative xs p)
    (k : Mode) (q : Nat) {cs : List Path.Frame} (good : Raw.Covers xs cs) :
    Gap q (units k (approx q p) q cs) (cost k p cs) (entries 0 [] cs) := by
  have a := (fixed_original (weight:=fun _ => 0)).mpr good
  have build := build_gap nonneg k q rfl [] (by rw [Nat.zero_add,good.1]) a.2
  have read : Gap q (Path.reads cs*q) (Path.reads cs) 0 := by
    simp [Gap,mul_comm]
  simpa only [Nat.add_zero] using build.add read

/-- If one and the same physical output is competitive at unbounded
resolutions on a fixed trace, then its true cost is competitive. -/
theorem close_gap {xs : List IDs} {p : Fees} (nonneg : Nonnegative xs p) (k : Mode)
    {alg cmp : List Path.Frame} (a : Raw.Covers xs alg) (b : Raw.Covers xs cmp)
    (often : Compact.Frequent (fun j =>
      units k (approx (j+1) p) (j+1) alg ≤ 5 * units k (approx (j+1) p) (j+1) cmp)) :
    cost k p alg ≤ 5 * cost k p cmp := by
  by_contra! bad
  let delta := cost k p alg - 5 * cost k p cmp
  have pos : 0 < delta := sub_pos.mpr bad
  obtain ⟨m,large⟩ := exists_nat_gt ((entries 0 [] alg : ℝ) / delta)
  obtain ⟨j,hj,le⟩ := often m
  have scale : (m : ℝ) ≤ ((j+1 : Nat) : ℝ) := Nat.cast_le.mpr (by omega)
  have tiny := (div_lt_iff₀ pos).mp (lt_of_lt_of_le large scale)
  have up := (approx_cost nonneg k (j+1) a).2
  have lo := (approx_cost nonneg k (j+1) b).1
  have step := (Nat.cast_le (α:=ℝ)).mpr le
  rw [Nat.cast_mul,Nat.cast_ofNat] at step
  unfold delta at tiny
  linarith only [up,lo,step,tiny]

#print axioms Ticket.Continuum.approx_cost
#print axioms Ticket.Continuum.close_gap
end
end Ticket.Continuum
