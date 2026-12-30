import IntactPath
import FractionThree
import InputIO

/-!
Fixed weights, one finite observation per arrival. Charge every retiring
file at its full write-time block count. The comparator pays only for
new files and probes. This theorem concerns the specified retirement
ledger, not the cost of arbitrary random access or a cache.
-/
namespace Ticket.Threshold.Cold
open Machine Machine.Raw Continuum RealPrice Once
noncomputable section

def scale (w : Nat → ℝ) (x : Nat) := 2*w x / 3
def charge (b : ℝ → Nat) (w : Nat → ℝ) (cs : List Path.Frame) :=
  Blocks.cost b none (fixedFee w) cs +
    Retirement.input (Retirement.tariff b none (fixedFee w)) cs

structure Tariff (b : ℝ → Nat) : Prop where
  near : Blocks.Admissible b 1
  min : ∀ z, 0 ≤ z → 1 ≤ b z

theorem headed : Tariff Blocks.headed :=
  ⟨Blocks.headed_one,fun _ _ => Nat.le_max_left _ _⟩

def Bounds (q a c r : Nat) :=
  a ≤ c*q ∧ 2*(c*q) ≤ 3*a + 2*(r*q)

theorem Bounds.plus {q a c r g h i : Nat} (u : Bounds q a c r) (v : Bounds q g h i) :
    Bounds q (a+g) (c+h) (r+i) := by
  unfold Bounds at *
  rw [Nat.add_mul,Nat.add_mul]
  omega

theorem Bounds.list {α : Type} {q : Nat} {v b : α → Nat} {fs : List α}
    (step : ∀ x ∈ fs, Bounds q (v x) (b x) 1) :
    Bounds q (fs.map v).sum (fs.map b).sum fs.length := by
  induction fs with
  | nil => simp [Bounds]
  | cons x xs ih =>
    obtain ⟨a,t⟩ := List.forall_mem_cons.mp step
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,List.length_cons,
      Nat.add_comm xs.length 1]
    exact a.plus (ih t)

variable {xs : List IDs} {w : Nat → ℝ} {b : ℝ → Nat} {obs : Nat → Nat}

theorem one (rule : Tariff b) (nn : ∀ x ∈ xs.flatten, 0 ≤ w x)
    (ok : Accurate 3 xs (scale w) obs) {f : IDs} (nd : f.Nodup) (sub : f ⊆ xs.flatten) :
    let q := Q 3 xs
    Bounds q (total (rounded 3 obs q) f) (b (f.map w).sum) 1 := by
  have pos := Blocks.sum_nonneg (xs:=f) (f:=w) (fun x h => nn x (sub h))
  have scaled : (f.map (scale w)).sum = 2*(f.map w).sum / 3 := by
    clear pos nd sub
    induction f with
    | nil => simp
    | cons x f ih =>
      rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih,scale]
      ring
  let q := Q 3 xs
  have qpos : 0 ≤ (q : ℝ) := Nat.cast_nonneg _
  obtain ⟨lo,hi⟩ := Once.file (by decide) ok nd sub
  rw [scaled] at lo hi
  obtain ⟨p,r⟩ := rule.near _ pos
  have low := mul_le_mul_of_nonneg_right p qpos
  have extra := mul_le_mul_of_nonneg_right r qpos
  have floor := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr (rule.min _ pos)) qpos
  dsimp only [q] at *
  constructor <;> apply (Nat.cast_le (α:=ℝ)).mp <;>
    push_cast at * <;> linarith only [lo,hi,low,extra,floor]

theorem payment (rule : Tariff b) (nn : ∀ x ∈ xs.flatten, 0 ≤ w x)
    (ok : Accurate 3 xs (scale w) obs) {i : Nat} (prev : Path.Frame) {cs : List Path.Frame}
    (stop : i+cs.length ≤ xs.length)
    (law : Path.OriginalFrom (fixed xs (rounded 3 obs (Q 3 xs))) i cs) :
    let q := Q 3 xs
    Bounds q (Path.buildFrom (fixed xs (rounded 3 obs q)) i prev cs)
      (Blocks.writesFrom b none (fixedFee w) i prev cs) (Path.reads cs) := by
  let q := Q 3 xs
  induction cs generalizing i prev with
  | nil => simp [Bounds,Path.buildFrom,Blocks.writesFrom,Path.reads]
  | cons c cs ih =>
    rw [List.length_cons] at stop
    obtain ⟨head,tail⟩ := law
    have sub := LSM.subset_frame rfl (show i < xs.length by omega) head
    have pay := Bounds.list (v:=total (rounded 3 obs q)) (b:=fun f : IDs => b (f.map w).sum)
      (fs:=Path.New prev c) (q:=q) (fun f h =>
        one rule nn ok (head.2.1 f (Path.mem_new.mp h).1)
          (fun _ hx => LSM.arrived_sub xs i (sub f (Path.mem_new.mp h).1 hx)))
    have step : Bounds q ((Path.New prev c).map (total (rounded 3 obs q))).sum
        ((Path.New prev c).map (fun f => b (f.map w).sum)).sum c.length := by
      have le : (Path.New prev c).length ≤ c.length := List.length_filter_le _ _
      have inc := Nat.mul_le_mul_right q le
      exact ⟨pay.1,pay.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 inc) _)⟩
    exact step.plus (ih c (by omega) tail)

theorem sandwich (rule : Tariff b) (nn : ∀ x ∈ xs.flatten, 0 ≤ w x)
    (ok : Accurate 3 xs (scale w) obs) {cs : List Path.Frame} (cover : Raw.Covers xs cs) :
    let q := Q 3 xs
    let g := score (fixed xs (rounded 3 obs q)) q cs
    g ≤ Blocks.cost b none (fixedFee w) cs*q ∧ charge b w cs*q ≤ 3*g := by
  let q := Q 3 xs
  have law := (fixed_original (weight:=rounded 3 obs q)).mpr cover
  have pay := payment rule nn ok [] (by rw [Nat.zero_add,cover.1]) law.2
  have read := Retirement.input_le cover (Retirement.tariff b none (fixedFee w))
  rw [Retirement.same_bill] at read
  have back := Nat.mul_le_mul_right q read
  dsimp only [score,Path.build,charge,Blocks.cost]
  simp only [Nat.add_mul]
  dsimp only [q,Bounds] at pay back
  omega

theorem nine (u : valid xs) (rule : Tariff b) (nn : ∀ x ∈ xs.flatten, 0 ≤ w x)
    (ok : Accurate 3 xs (scale w) obs) :
    let out := Runs.stream xs (prices 3 obs)
    Raw.Covers xs out ∧ ∀ cmp, Raw.Covers xs cmp →
      charge b w out ≤ 9 * Blocks.cost b none (fixedFee w) cmp := by
  rw [Runs.stream_map]
  obtain ⟨good,all⟩ := Once.grid (d:=3) (by decide) xs u obs
  refine ⟨good,?_⟩
  intro cmp cover
  have hi := (sandwich rule nn ok good).2
  have lo := (sandwich rule nn ok cover).1
  have bill := all cmp cover
  apply (Nat.mul_le_mul_right_iff (show 0 < Q 3 xs from den_pos _ _)).mp
  change charge b w (policy 3 xs obs) * Q 3 xs ≤ _
  rw [Nat.mul_assoc]
  omega

theorem routed (u : valid xs) (rule : Tariff b) (nn : ∀ x ∈ xs.flatten, 0 ≤ w x)
    (ok : Accurate 3 xs (scale w) obs) :
    let out := Runs.stream xs (prices 3 obs)
    Whole.Certified xs out ∧ ∀ cmp, Raw.Covers xs cmp →
      Retirement.io id b none (fixedFee w) out ≤ 9 * Blocks.cost b none (fixedFee w) cmp := by
  have all := IntactScan.stream u (prices 3 obs)
  refine ⟨all,?_⟩
  intro cmp cover
  exact Nat.le_trans (Nat.add_le_add_left (Retirement.raw_le all _) _)
    ((nine u rule nn ok).2 cmp cover)

#print axioms routed
#print axioms one
#print axioms payment
#print axioms sandwich
#print axioms nine
end
end Ticket.Threshold.Cold
