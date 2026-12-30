import Coordinate
import Heaped

/-!
Cold probe model. Output blocks and queries are paid, computation and
input blocks are not charged. A materialization is billed on the total
file payload, not by rounding each constituent separately. The padding
function may reserve a header even when all values are zero.
-/
namespace Ticket.Blocks
open Machine Machine.Raw Continuum Dyadic
noncomputable section

def Admissible (blocks : ℝ → Nat) (h : Nat) :=
  ∀ z, 0 ≤ z → z ≤ (blocks z : ℝ) ∧ (blocks z : ℝ) ≤ z + h

def rounded (z : ℝ) := ⌈z⌉₊
def headed (z : ℝ) := max 1 ⌈z⌉₊

theorem rounded_one : Admissible rounded 1 := by
  intro z pos
  rw [Nat.cast_one]
  exact ⟨Nat.le_ceil z,(Nat.ceil_lt_add_one pos).le⟩

theorem headed_one : Admissible headed 1 := by
  intro z pos
  unfold headed
  rw [Nat.cast_one,Nat.cast_max,Nat.cast_one]
  exact ⟨le_trans (Nat.le_ceil z) (le_max_right _ _),
    max_le (le_add_of_nonneg_left pos) (Nat.ceil_lt_add_one pos).le⟩

def writesFrom (blocks : ℝ → Nat) (k : Mode) (p : Fees)
    (i : Nat) (prev : Path.Frame) : List Path.Frame → Nat
  | [] => 0
  | c::cs => ((Path.New prev c).map fun f => blocks (f.map (bill k p i f)).sum).sum +
      writesFrom blocks k p (i+1) c cs

def cost (blocks : ℝ → Nat) (k : Mode) (p : Fees) (cs : List Path.Frame) :=
  writesFrom blocks k p 0 [] cs + Path.reads cs

theorem sum_nonneg {α : Type} {f : α → ℝ} {xs : List α}
    (pos : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨u,v⟩ := List.forall_mem_cons.mp pos
    exact add_nonneg u (ih v)

theorem sum_blocks {α : Type} {f : α → ℝ} {xs : List α} {h : Nat} {blocks : ℝ → Nat}
    (bound : Admissible blocks h) (pos : ∀ x ∈ xs, 0 ≤ f x) :
    (xs.map f).sum ≤ ((xs.map fun x => blocks (f x)).sum : Nat) ∧
    (((xs.map fun x => blocks (f x)).sum : Nat) : ℝ) ≤
      (xs.map f).sum + (xs.length : ℝ)*h := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨u,v⟩ := List.forall_mem_cons.mp pos
    obtain ⟨low,up⟩ := ih v
    obtain ⟨left,right⟩ := bound _ u
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,List.length_cons,
      Nat.cast_succ,add_mul,one_mul]
    exact ⟨add_le_add left low,by linarith only [up,right]⟩

theorem writing {xs : List IDs} {p : Fees} {s : Path.Input} {h : Nat} {blocks : ℝ → Nat}
    (bound : Admissible blocks h) (nonneg : Nonnegative xs p) (k : Mode)
    (born : s.born = birth xs) {i : Nat} (prev : Path.Frame) {cs : List Path.Frame}
    (stop : i+cs.length ≤ xs.length) (good : Path.OriginalFrom s i cs) :
    buildFrom k p i prev cs ≤ (writesFrom blocks k p i prev cs : ℝ) ∧
    (writesFrom blocks k p i prev cs : ℝ) ≤
      buildFrom k p i prev cs + (Path.reads cs : ℝ)*h := by
  induction cs generalizing i prev with
  | nil => simp [writesFrom,buildFrom,Path.reads]
  | cons c cs ih =>
    rw [List.length_cons] at stop
    have inside : i < xs.length := by omega
    obtain ⟨head,tail⟩ := good
    have sub := LSM.subset_frame born inside head
    obtain ⟨lo,hi⟩ := ih c (by omega) tail
    have pay : ∀ f ∈ Path.New prev c, 0 ≤ (f.map (bill k p i f)).sum := by
      intro f hf
      apply sum_nonneg
      intro x hx
      have pos := nonneg i inside x (sub f (Path.mem_new.mp hf).1 hx)
      cases k with
      | none => exact pos
      | some s =>
        simp only [bill]
        split
        · exact pos
        · exact le_rfl
    obtain ⟨first,last⟩ := sum_blocks (f:=fun f : IDs => (f.map (bill k p i f)).sum) bound pay
    have few : (Path.New prev c).length ≤ c.length := List.length_filter_le _ _
    have n := mul_le_mul_of_nonneg_right ((Nat.cast_le (α:=ℝ)).mpr few) (Nat.cast_nonneg h)
    have count : Path.reads (c::cs) = c.length + Path.reads cs := rfl
    rw [buildFrom,writesFrom,count,Nat.cast_add,Nat.cast_add,add_mul]
    exact ⟨add_le_add first lo,by linarith only [last,n,hi]⟩

theorem sandwich {xs : List IDs} {p : Fees} {h : Nat} {blocks : ℝ → Nat}
    (bound : Admissible blocks h) (nonneg : Nonnegative xs p) (k : Mode)
    {cs : List Path.Frame} (good : Raw.Covers xs cs) :
    Continuum.cost k p cs ≤ (cost blocks k p cs : ℝ) ∧
    (cost blocks k p cs : ℝ) ≤ Continuum.cost k p cs + (Path.reads cs : ℝ)*h := by
  have a := (fixed_original (weight:=fun _ => 0)).mpr good
  obtain ⟨lo,hi⟩ := writing bound nonneg k rfl [] (by rw [Nat.zero_add,good.1]) a.2
  rw [Continuum.cost,cost,Nat.cast_add]
  exact ⟨add_le_add lo le_rfl,by linarith only [hi]⟩

/-- The proof uses the *integrality* of the comparison bill. A direct
application of the noisy read bound would leave an additive constant. -/
theorem padded {xs : List IDs} {p : Fees} {obs : Answers} {h : Nat} {blocks : ℝ → Nat}
    (bound : Admissible blocks h) (k : Mode)
    (fall : Continuum.Falling xs p) (nonneg : Nonnegative xs p)
    (u : valid xs) (ord : Continuum.Ordered k xs) (ok : Close xs p obs) :
    let cs := Heaped.output k xs obs
    Raw.Covers xs cs ∧ ∀ cmp, Raw.Covers xs cmp →
      Path.reads cs ≤ cost blocks k p cmp ∧
      cost blocks k p cs ≤ (5+h)*cost blocks k p cmp := by
  rw [Heaped.output_eq u]
  obtain ⟨good,five⟩ := Dyadic.five k fall nonneg u ord ok
  refine ⟨good,?_⟩
  intro cmp legal
  have cmpBill := (sandwich bound nonneg k legal).1
  have algBill := (sandwich bound nonneg k good).2
  have upper := five cmp legal
  have rd := integer_read k fall nonneg u ord ok legal cmpBill
  refine ⟨rd,?_⟩
  apply (Nat.cast_le (α:=ℝ)).mp
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,add_mul,mul_comm (h : ℝ)]
  have r := mul_le_mul_of_nonneg_right ((Nat.cast_le (α:=ℝ)).mpr rd) (Nat.cast_nonneg h)
  linarith only [algBill,cmpBill,upper,r]

theorem six {xs : List IDs} {p : Fees} {obs : Answers} (k : Mode)
    (fall : Continuum.Falling xs p) (nonneg : Nonnegative xs p)
    (u : valid xs) (ord : Continuum.Ordered k xs) (ok : Close xs p obs) :
    let cs := Heaped.output k xs obs
    Raw.Covers xs cs ∧ ∀ cmp, Raw.Covers xs cmp →
      cost rounded k p cs ≤ 6*cost rounded k p cmp ∧
      cost headed k p cs ≤ 6*cost headed k p cmp := by
  obtain ⟨good,upper⟩ := padded rounded_one k fall nonneg u ord ok
  have also := (padded headed_one k fall nonneg u ord ok).2
  exact ⟨good,fun cmp legal => ⟨(upper cmp legal).2,(also cmp legal).2⟩⟩

#print axioms Ticket.Blocks.padded
#print axioms Ticket.Blocks.six
end
end Ticket.Blocks
