import TSCDriver
import OneQuote

/-!
The executable run-length version of Threshold uses fractions with
individual denominators. Both sides of the comparison below use the
real-valued cost of the original input, including the unit query charge.
-/
namespace Ticket.Threshold.FractionThree
open Machine Machine.Raw Continuum RealPrice
noncomputable section

def value (w : Cursor.Prices) (x : Nat) : ℝ := (w x).num / ((w x).den : ℝ)

theorem scale {x q : Nat} {w : Cursor.Prices} (dvd : (w x).den ∣ q) :
    (Cursor.units w q x : ℝ) = (q : ℝ)*value w x := by
  have pos : 0 < ((w x).den : ℝ) := Nat.cast_pos.mpr (w x).pos
  rw [value,← mul_div_assoc,eq_div_iff (ne_of_gt pos),← Nat.cast_mul,
    mul_comm (q : ℝ),← Nat.cast_mul]
  exact congrArg Nat.cast (Fractional.Fee.exact_units dvd)

theorem pay {α : Type} {g : α → Nat} {r : α → ℝ} {q : Nat} {l : List α}
    (same : ∀ x ∈ l, (g x : ℝ) = (q : ℝ)*r x) :
    ((l.map g).sum : ℝ) = (q : ℝ)*(l.map r).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp same
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Nat.cast_add,mul_add,a,ih b]

variable {xs : List IDs} {w : Cursor.Prices} {q : Nat}

theorem fees (fits : Cursor.Fits xs w q)
    {i : Nat} (prev : Path.Frame) {cs : List Path.Frame} (stop : i+cs.length ≤ xs.length)
    (ok : Path.OriginalFrom (fixed xs (Cursor.units w q)) i cs) :
    (Path.buildFrom (fixed xs (Cursor.units w q)) i prev cs : ℝ) =
      (q : ℝ)*Continuum.buildFrom none (fixedFee (value w)) i prev cs := by
  induction cs generalizing i prev with
  | nil => simp [Path.buildFrom,Continuum.buildFrom]
  | cons c cs ih =>
    rw [List.length_cons] at stop
    obtain ⟨head,tail⟩ := ok
    have sub := LSM.subset_frame rfl (show i<xs.length by omega) head
    rw [Path.buildFrom,Continuum.buildFrom,Nat.cast_add,mul_add,ih c (by omega) tail]
    apply congrArg (· + _)
    apply pay
    intro f hf
    apply pay
    intro x hx
    exact scale (fits _ (LSM.arrived_sub xs i (sub f (Path.mem_new.mp hf).1 hx)))

theorem cost_eq (fits : Cursor.Fits xs w q) {cs : List Path.Frame} (cov : Raw.Covers xs cs) :
    (score (fixed xs (Cursor.units w q)) q cs : ℝ) =
      (q : ℝ)*Continuum.cost none (fixedFee (value w)) cs := by
  have ok := (fixed_original (weight:=Cursor.units w q)).mpr cov
  unfold score Path.build Continuum.cost
  rw [Nat.cast_add,Nat.cast_mul,mul_add,fees fits [] (by rw [Nat.zero_add,cov.1]) ok.2,mul_comm (q : ℝ) (Path.reads cs : ℝ)]

theorem stream (u : valid xs) (w : Cursor.Prices) :
    Competes xs (value w) (Runs.stream xs w) := by
  obtain ⟨good,all⟩ := Runs.stream_three xs w u
  refine ⟨good,?_⟩
  intro cmp law
  have step := (Nat.cast_le (α:=ℝ)).mpr (all cmp law)
  have fits := Cursor.denom_ok xs w
  rw [Nat.cast_mul,Nat.cast_ofNat,cost_eq fits good,cost_eq fits law] at step
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α:=ℝ) |>.mpr (Cursor.denom_pos xs w))
  linarith only [step]

theorem observed {d : Nat} (hd : 0 < d) (u : valid xs) {v : Nat → ℝ} {obs : Nat → Nat}
    (acc : Once.Accurate d xs v obs) :
    let my := Runs.stream xs (Once.prices d obs)
    Raw.Covers xs my ∧ ∀ cmp, Raw.Covers xs cmp →
      (d : ℝ)*Continuum.cost none (fixedFee v) my ≤
        3*((d : ℝ)*Continuum.cost none (fixedFee v) cmp + (Path.reads cmp : ℝ)) := by
  rw [Runs.stream_map]
  exact Once.effective hd u acc

#print axioms scale
#print axioms cost_eq
#print axioms stream
#print axioms observed
end
end Ticket.Threshold.FractionThree
