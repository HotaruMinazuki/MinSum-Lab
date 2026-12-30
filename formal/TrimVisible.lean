import TrimBirth

/-! Make the price table public only on arrived IDs. One positive unit
per version permits deletion of every original price unit, even at birth. -/
namespace Ticket.Threshold.Changing
open Machine Machine.Raw

def pad (xs : List IDs) (w : Nat → Nat → Nat) (i x : Nat) :=
  if x ∈ arrived xs i then w i x + 1 else 0

def compute (xs : List IDs) (w : Nat → Nat → Nat) (q : Nat) :=
  online xs (pad xs w) q

variable {w v : Nat → Nat → Nat} {xs ys : List IDs} {t n q : Nat}

theorem pad_active (xs : List IDs) (w : Nat → Nat → Nat) : Active xs (pad xs w) := by
  intro i _ x hx
  simp [pad,hx]

theorem pad_falling (fall : Falling xs w) : Falling xs (pad xs w) := by
  intro x i j hx le stop
  simp only [pad,if_pos hx,if_pos (LSM.grow le hx)]
  exact Nat.succ_le_succ (fall hx le stop)

theorem same_drive {ins other : Nat → IDs} {a b : Nat}
    (seen : ∀ j, t ≤ j → j < t+n → ins j = other j ∧ w j = v j)
    (left : n ≤ a) (right : n ≤ b) (ps : List Pool) :
    (drive w ins t ps a).take n = (drive v other t ps b).take n := by
  induction n generalizing a b t ps with
  | zero => simp
  | succ n ih =>
    obtain ⟨same,eq⟩ := seen t (Nat.le_refl _) (by omega)
    cases a with
    | zero => omega
    | succ a =>
      cases b with
      | zero => omega
      | succ b =>
        rw [drive,drive,List.take_succ_cons,List.take_succ_cons,← same,← eq]
        exact congrArg (List.cons _) (ih (fun j lo hi => seen j (by omega) (by omega))
          (by omega) (by omega) _)

theorem causal (pos : 0<q) (lh : n ≤ xs.length) (rh : n ≤ ys.length)
    (same : xs.take n = ys.take n)
    (seen : ∀ i, i<n → ∀ x ∈ arrived xs i, w i x=v i x) :
    (compute xs w q).take n = (compute ys v q).take n := by
  apply sample_take pos lh rh
  apply same_drive _ (Nat.mul_le_mul_right q lh) (Nat.mul_le_mul_right q rh)
  intro j _ hi
  have idx := (Nat.div_lt_iff_lt_mul pos).mpr (show j<n*q by omega)
  refine ⟨by simp only [expand,get_prefix same _ idx],?_⟩
  funext x
  simp only [pad,← LSM.arrived_eq same idx]
  split
  · rw [seen _ idx _ (by assumption)]
  · rfl

theorem paid_one {i : Nat} {f : IDs} (w : Nat → Nat → Nat) (sub : f ⊆ arrived xs i) :
    (f.map (pad xs w i)).sum = (f.map (w i)).sum + f.length := by
  induction f with
  | nil => simp
  | cons x f ih =>
    have rest := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
    have first : pad xs w i x = w i x + 1 := if_pos (sub List.mem_cons_self)
    rw [List.map_cons,List.sum_cons,first,rest,List.map_cons,List.sum_cons,List.length_cons]
    omega

theorem paid_frame {i : Nat} (w : Nat → Nat → Nat) {fs : Path.Frame}
    (sub : ∀ f ∈ fs, f ⊆ arrived xs i) :
    (fs.map fun f => (f.map (pad xs w i)).sum).sum =
      (fs.map fun f => (f.map (w i)).sum).sum + (fs.map List.length).sum := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
    obtain ⟨here,later⟩ := List.forall_mem_cons.mp sub
    simp only [List.map_cons,List.sum_cons,paid_one w here,ih later]
    omega

def entries (i : Nat) (prev : Path.Frame) : List Path.Frame → Nat
  | [] => 0
  | c::cs => ((Path.New prev c).map List.length).sum + entries (i+1) c cs

theorem pad_write_from (fall : Falling xs w) {i : Nat} (prev : Path.Frame)
    {cs : List Path.Frame} (stop : i+cs.length ≤ xs.length)
    (good : Path.OriginalFrom (dynamic xs w fall) i cs) :
    Path.buildFrom (dynamic xs (pad xs w) (pad_falling fall)) i prev cs =
      Path.buildFrom (dynamic xs w fall) i prev cs + entries i prev cs := by
  induction cs generalizing i prev with
  | nil => rfl
  | cons c cs ih =>
    rw [List.length_cons] at stop
    obtain ⟨head,tail⟩ := good
    have sub := LSM.subset_frame rfl (show i<xs.length by omega) head
    have now := paid_frame w (fs:=Path.New prev c)
      (fun f hf => sub _ (Path.mem_new.mp hf).1)
    rw [Path.buildFrom,Path.buildFrom,entries,ih c (by omega) tail]
    simp only [dynamic] at now ⊢
    omega

theorem pad_write (fall : Falling xs w) {cs : List Path.Frame} (good : Raw.Covers xs cs) :
    Path.build (dynamic xs (pad xs w) (pad_falling fall)) cs =
      Path.build (dynamic xs w fall) cs + entries 0 [] cs :=
  pad_write_from fall [] (by rw [Nat.zero_add,good.1]; omega) (dynamic_original.mpr good).2

theorem comparison (nz : 0<q) (u : valid xs) (fall : Falling xs w) :
    let p := dynamic xs w fall
    let out := compute xs w q
    Raw.Covers xs out ∧ ∀ cmp, Raw.Covers xs cmp →
      score p q out ≤ 4 * (Path.build p cmp + entries 0 [] cmp) + 3 * (Path.reads cmp*q) ∧
      Path.build p out ≤ 3 * (Path.build p cmp + entries 0 [] cmp) + 2 * (Path.reads cmp*q) := by
  obtain ⟨ok,all⟩ := separate nz u (pad_active xs w) (pad_falling fall)
  refine ⟨ok,?_⟩
  intro cmp cover
  have both := all cmp cover
  unfold score at both ⊢
  rw [pad_write fall ok,pad_write fall cover] at both
  unfold compute
  constructor <;> omega

#print axioms causal
#print axioms pad_write
#print axioms comparison
end Ticket.Threshold.Changing
