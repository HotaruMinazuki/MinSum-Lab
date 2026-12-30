import Balance
import PhysicalPayload
import MainResult

/-! Two applications of the balanced strategy. First, an unconditional
online map (even the behaviour after an invalid price increase is causal).
Second, a comparator that need only store current versions. -/
namespace Ticket.Threshold.Balanced
open Machine Machine.Raw Continuum
noncomputable section

variable {k l : Mode} {xs ys : List IDs} {p r : Fees} {n : Nat}

def clip (xs : List IDs) (p : Fees) : Fees
  | 0,x => p 0 x
  | i+1,x => if x ∈ arrived xs i then min (p (i+1) x) (clip xs p i x) else p (i+1) x

theorem falls (xs : List IDs) (p : Fees) : Continuum.Falling xs (clip xs p) := by
  intro x i j mem ij stop
  induction j with
  | zero => have : i = 0 := by omega
            subst i
            exact le_rfl
  | succ j ih =>
    by_cases eq : i=j+1
    · subst i
      exact le_rfl
    have le : i≤j := by omega
    rw [clip,if_pos (LSM.grow le mem)]
    exact (min_le_right _ _).trans (ih le (by omega))

theorem unchanged (fall : Continuum.Falling xs p)
    {i : Nat} (hi : i < xs.length) (x : Nat) : clip xs p i x = p i x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [clip]
    split
    · rename_i here
      rw [ih (by omega),min_eq_left (fall here (Nat.le_succ _) hi)]
    · rfl

theorem agree (same : xs.take n = ys.take n)
    (seen : ∀ i, i<n → ∀ x ∈ arrived xs i, p i x=r i x)
    {i : Nat} (hi : i<n) {x : Nat} (hx : x ∈ arrived xs i) :
    clip xs p i x=clip ys r i x := by
  induction i with
  | zero => exact seen 0 hi x hx
  | succ i ih =>
    rw [clip,clip,seen _ hi _ hx,← LSM.arrived_eq same (show i<n by omega)]
    split
    · rw [ih (by omega) (by assumption)]
    · rfl

def safe (k : Mode) (xs : List IDs) (p : Fees) := policy k xs (clip xs p)

theorem always_online : MinSum.Online safe := by
  intro k l xs ys p r n u _ lh rh same keys seen
  exact online u (falls xs p) lh rh same keys (fun _ hi _ hx => agree same seen hi hx)

theorem deterministic :
    ∃ a : MinSum.Strategy, MinSum.Online a ∧
      ∀ k xs p, valid xs → Continuum.Ordered k xs →
        Nonnegative xs p → Continuum.Falling xs p → Raw.Covers xs (a k xs p) ∧
          ∀ cmp, Raw.Covers xs cmp →
            Continuum.cost k p (a k xs p) ≤ (2 + Real.sqrt 3) * Continuum.cost k p cmp := by
  refine ⟨safe,always_online,?_⟩
  intro k xs p u ord nn fall
  have good := optimal_scale fall nn u ord
  have equal := online (k:=k) (l:=k) (r:=clip xs p) u fall (Nat.le_refl _) (Nat.le_refl _)
    rfl (fun i _ => by cases k <;> simp [Match,LSM.Match])
    (fun _ hi x _ => (unchanged fall hi x).symm)
  have len (v : Fees) : (policy k xs v).length=xs.length := Compact.length _ _
  rw [List.take_of_length_le (Nat.le_of_eq (len p)),
      List.take_of_length_le (Nat.le_of_eq (len (clip xs p)))] at equal
  unfold safe
  rw [← equal]
  exact good
#print axioms always_online
#print axioms deterministic
end
end Ticket.Threshold.Balanced

namespace Ticket.LSM.Resident
open Machine Machine.Raw Continuum Threshold.Balanced
noncomputable section

variable {k l : Schema} {xs ys : List IDs} {p r : Fees} {n : Nat}

theorem same_build (k : Schema) (xs : List IDs) (p : Fees)
    {i : Nat} (old : Path.Frame) {cs : List Path.Frame}
    (stop : i+cs.length ≤ xs.length)
    (legal : Path.OriginalFrom (fixed xs (fun _ => 0)) i cs) :
    Continuum.buildFrom (some k) (price k xs p) i old cs =
    Continuum.buildFrom none (price k xs p) i old cs := by
  induction cs generalizing i old with
  | nil => rfl
  | cons c cs ih =>
    rw [List.length_cons] at stop
    obtain ⟨head,tail⟩ := legal
    have sub := subset_frame rfl (show i<xs.length by omega) head
    rw [Continuum.buildFrom,Continuum.buildFrom,ih c (by omega) tail]
    congr 1
    apply congrArg List.sum
    apply List.map_congr_left
    intro f hf
    apply congrArg List.sum
    apply List.map_congr_left
    intro x _
    by_cases live : Fresh k (arrived xs i) x
    · simp [bill,earlier (sub _ (Path.mem_new.mp hf).1) live]
    · simp [bill,price,live]

def balanced (k : Schema) (xs : List IDs) (p : Fees) := policy none xs (price k xs p)

theorem balanced_cost (nn : Nonneg k xs p) (decay : Declines k xs p)
    (u : valid xs) (ord : LSM.Ordered k xs) :
    Holds k xs (balanced k xs p) ∧ ∀ cmp, Holds k xs cmp →
      invoice k xs p (balanced k xs p) ≤ (2+Real.sqrt 3)*invoice k xs p cmp := by
  obtain ⟨ok,comp⟩ := decreasing (falling nn decay) (feasible nn) u
  refine ⟨⟨ok.1,?_⟩,?_⟩
  · intro i hi
    obtain ⟨_,nd,all⟩ := ok.2 i hi
    exact ⟨fun f hf => ⟨nd _ hf,fun x hx => (all x).mpr ⟨f,hf,hx⟩⟩,
      fun x hx _ => (all x).mp hx⟩
  · intro cmp hold
    have good := covers ord u hold
    have lower := real_transfer ord u nn hold
    have same := same_build k xs p [] (by rw [Nat.zero_add,good.1])
      ((fixed_original (weight:=fun _ => 0)).mpr good).2
    unfold Continuum.cost at lower
    rw [same] at lower
    exact (comp _ good).trans (mul_le_mul_of_nonneg_left lower
      (show 0 ≤ factor by unfold factor; exact add_nonneg (by norm_num) (Real.sqrt_nonneg _)))

theorem balanced_causal (nn : Nonneg k xs p) (decay : Declines k xs p)
    (u : valid xs) (lh : n≤xs.length) (rh : n≤ys.length)
    (same : xs.take n=ys.take n)
    (keys : ∀ i, i<n → LSM.Match k l (arrived xs i))
    (seen : ∀ i, i<n → ∀ x ∈ arrived xs i, Fresh k (arrived xs i) x → p i x=r i x) :
    (balanced k xs p).take n=(balanced l ys r).take n := by
  apply Threshold.Balanced.online (k:=none) (l:=none) (r:=price l ys r) u (falling nn decay) lh rh same (fun _ _ => trivial)
  intro i hi x hx
  simp only [price,← arrived_eq same hi,← fresh_eq (keys i hi) hx]
  split
  · exact seen _ hi _ hx (by assumption)
  · rfl

#print axioms same_build
#print axioms balanced_cost
#print axioms balanced_causal
end
end Ticket.LSM.Resident
