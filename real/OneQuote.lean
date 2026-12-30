import QuoteGrid
import ThresholdReal

/-! An explicit effective variant of the static result. Every version
requires only one possibly inaccurate natural observation at birth. The
loss can be made arbitrarily small with no bound on the length or weights. -/
namespace Ticket.Threshold.Once
open Machine Machine.Raw Continuum RealPrice
noncomputable section

def Accurate (d : Nat) (xs : List IDs) (w : Nat → ℝ) (obs : Nat → Nat) :=
  ∀ x ∈ xs.flatten, (D d x : ℝ)*w x ≤ (obs x : ℝ)+1 ∧
    (obs x : ℝ) ≤ (D d x : ℝ)*w x+1

theorem possible {xs : List IDs} {w : Nat → ℝ} (nn : ∀ x ∈ xs.flatten, 0 ≤ w x)
    (d : Nat) : Accurate d xs w (fun x => ⌊(D d x : ℝ)*w x⌋₊) := by
  intro x hx
  exact ⟨(Nat.lt_floor_add_one _).le,
    (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (nn x hx))).trans (le_add_of_nonneg_right zero_le_one)⟩

def Bound (q d a : Nat) (b : ℝ) (e : Nat) :=
  (q : ℝ)*b ≤ a ∧ (d : ℝ)*((a : ℝ) - q*b) ≤ e

theorem Bound.zero (q d : Nat) : Bound q d 0 0 0 := by simp [Bound]

theorem Bound.weaken {a d q e f : Nat} {b : ℝ} (h : Bound q d a b e) (le : e ≤ f) :
    Bound q d a b f := ⟨h.1,h.2.trans (Nat.cast_le.mpr le)⟩

theorem Bound.append {q d a c e f : Nat} {b g : ℝ}
    (x : Bound q d a b e) (y : Bound q d c g f) : Bound q d (a+c) (b+g) (e+f) := by
  unfold Bound
  rw [Nat.cast_add,Nat.cast_add,mul_add]
  refine ⟨add_le_add x.1 y.1,?_⟩
  linarith only [x.2,y.2]

theorem Bound.list {α : Type} {d q : Nat} {u : α → Nat} {w : α → ℝ} {e : α → Nat}
    {xs : List α} (h : ∀ x ∈ xs, Bound q d (u x) (w x) (e x)) :
    Bound q d (xs.map u).sum (xs.map w).sum (xs.map e).sum := by
  induction xs with
  | nil => exact Bound.zero _ _
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp h
    simp only [List.map_cons,List.sum_cons]
    exact head.append (ih tail)

variable {d : Nat} {xs : List IDs} {obs : Nat → Nat} {w : Nat → ℝ}

theorem point (hd : 0 < d) (acc : Accurate d xs w obs) {x : Nat} (hx : x ∈ xs.flatten) :
    let q := Q d xs
    Bound q d (rounded d obs q x) (w x) (d * err d q x) := by
  let q := Q d xs
  let a := q / D d x
  have eq : (D d x : ℝ)*a = (q : ℝ) := by
    rw [← Nat.cast_mul,Nat.mul_div_cancel' (divides hd hx)]
  have mul : (D d x : ℝ)*w x*a = (q : ℝ)*w x := by rw [mul_right_comm,eq]
  obtain ⟨l,r⟩ := acc x hx
  have left := mul_le_mul_of_nonneg_right l (Nat.cast_nonneg (α:=ℝ) a)
  have right := mul_le_mul_of_nonneg_right r (Nat.cast_nonneg (α:=ℝ) a)
  rw [mul] at left
  rw [add_mul,mul] at right
  change (q : ℝ)*w x ≤ ((obs x+1)*a : Nat) ∧
    (d : ℝ)*((((obs x+1)*a : Nat) : ℝ) - (q : ℝ)*w x) ≤ ((d * (2*a) : Nat) : ℝ)
  push_cast
  refine ⟨left,mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)⟩
  linarith only [right]

theorem file (hd : 0 < d) (acc : Accurate d xs w obs) {f : IDs}
    (nd : f.Nodup) (sub : f ⊆ xs.flatten) :
    let q := Q d xs
    Bound q d (total (rounded d obs q) f) (f.map w).sum q := by
  let q := Q d xs
  have identity : (f.map fun x => d * err d q x).sum = d * total (err d q) f := by
    induction f with
    | nil => simp
    | cons x f ih =>
      rw [List.map_cons,List.sum_cons,total_cons,Nat.mul_add,
        ih (List.nodup_cons.mp nd).2 (fun y h => sub (List.mem_cons_of_mem _ h))]
  have charge := Bound.list (u:=rounded d obs q) (w:=w) (e:=fun x => d * err d q x)
    (xs:=f) (fun x h => point hd acc (sub h))
  rw [identity] at charge
  exact charge.weaken (reserve d q nd)

theorem build (hd : 0<d) (acc : Accurate d xs w obs)
    {i : Nat} (prev : Path.Frame) {cs : List Path.Frame} (stop : i+cs.length ≤ xs.length)
    (good : Path.OriginalFrom (fixed xs (rounded d obs (Q d xs))) i cs) :
    let q := Q d xs
    Bound q d (Path.buildFrom (fixed xs (rounded d obs q)) i prev cs)
      (Continuum.buildFrom none (fixedFee w) i prev cs) (Path.reads cs * q) := by
  let q := Q d xs
  induction cs generalizing i prev with
  | nil =>
    change Bound q d 0 0 (0*q)
    rw [Nat.zero_mul]
    exact Bound.zero _ _
  | cons c cs ih =>
    rw [List.length_cons] at stop
    obtain ⟨head,tail⟩ := good
    have sub := LSM.subset_frame rfl (show i < xs.length by omega) head
    have charges := Bound.list (u:=total (rounded d obs q)) (w:=fun f : IDs => (f.map w).sum)
      (e:=fun _ => q) (xs:=Path.New prev c) (fun f hf =>
        file hd acc (head.2.1 f (Path.mem_new.mp hf).1)
          (fun _ h => LSM.arrived_sub xs i (sub f (Path.mem_new.mp hf).1 h)))
    have count : ∀ l : Path.Frame, (l.map fun _ => q).sum = l.length*q := by
      intro l
      induction l with
      | nil => simp
      | cons f l h => rw [List.map_cons,List.sum_cons,h,List.length_cons,Nat.succ_mul,Nat.add_comm]
    rw [count] at charges
    have few : (Path.New prev c).length ≤ c.length := List.length_filter_le _ _
    have step := charges.weaken (Nat.mul_le_mul_right q few)
    have len : Path.reads (c::cs) = c.length + Path.reads cs := rfl
    dsimp only
    rw [len,Nat.add_mul]
    exact step.append (ih c (by omega) tail)

theorem compare (hd : 0 < d) (acc : Accurate d xs w obs) {cs : List Path.Frame}
    (good : Raw.Covers xs cs) :
    let q := Q d xs
    Bound q d (score (fixed xs (rounded d obs q)) q cs)
      (Continuum.cost none (fixedFee w) cs) (Path.reads cs*q) := by
  let q := Q d xs
  have law := (fixed_original (weight:=rounded d obs q)).mpr good
  have a := build hd acc [] (by rw [Nat.zero_add,good.1]) law.2
  have read : Bound q d (Path.reads cs*q) (Path.reads cs) 0 := by
    simp [Bound,mul_comm]
  exact a.append read

theorem effective (hd : 0 < d) (u : valid xs) (acc : Accurate d xs w obs) :
    let my := policy d xs obs
    Raw.Covers xs my ∧ ∀ cmp, Raw.Covers xs cmp →
      (d : ℝ)*Continuum.cost none (fixedFee w) my ≤
        3*((d : ℝ)*Continuum.cost none (fixedFee w) cmp + (Path.reads cmp : ℝ)) := by
  let q := Q d xs
  obtain ⟨law,all⟩ := grid hd xs u obs
  refine ⟨law,?_⟩
  intro cmp cover
  have a := (compare hd acc law).1
  have b := (compare hd acc cover).2
  rw [Nat.cast_mul] at b
  have bound := (Nat.cast_le (α:=ℝ)).mpr (all cmp cover)
  rw [Nat.cast_mul,Nat.cast_ofNat] at bound
  have mul := mul_le_mul_of_nonneg_left (a.trans bound) (Nat.cast_nonneg (α:=ℝ) d)
  have pos : 0 < (q : ℝ) := Nat.cast_pos.mpr (den_pos _ _)
  apply le_of_mul_le_mul_left _ pos
  unfold q at *
  linarith only [b,mul]

#print axioms possible
#print axioms point
#print axioms compare
#print axioms effective
end
end Ticket.Threshold.Once
