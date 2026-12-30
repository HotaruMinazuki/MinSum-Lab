import Reclaimed
import Charged

/-! Exact optimality under complete replacement. The controller is the
same one used for arbitrary workloads. No advice, flag or prediction is
needed. This proof even allows arbitrary nonnegative time-varying fees
and arbitrary observations in this class. -/
namespace Ticket.Dyadic.Latest
open Machine Machine.Raw LSM LSM.Surface Continuum
open Machine.Leftist.View

theorem payload_sum (k : Schema) (p : Fees) (i : Nat) (f : IDs) :
    (f.map (bill (some k) p i f)).sum = ((payload k f).map (p i)).sum := by
  unfold payload
  generalize f = z at *
  suffices ∀ ys : IDs, (ys.map (bill (some k) p i z)).sum =
      ((ys.filter fun x => decide (Fresh k z x)).map (p i)).sum from this z
  intro ys
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : LSM.Fresh k z y
    · rw [List.map_cons,List.sum_cons,ih]
      simp [List.filter_cons,bill,h]
    · rw [List.map_cons,List.sum_cons,ih]
      simp [List.filter_cons,bill,h]

theorem add_rows (xs ys : List ℝ) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [List.cons_append,List.sum_cons,List.sum_cons,ih,add_assoc]

theorem flatten_fee (k : Schema) (p : Fees) (i : Nat) (c : Path.Frame) :
    (c.map fun f => (f.map (bill (some k) p i f)).sum).sum =
    ((c.flatMap (payload k)).map (p i)).sum := by
  induction c with
  | nil => rfl
  | cons f c ih =>
    rw [List.map_cons,List.sum_cons,payload_sum,ih,List.flatMap_cons,List.map_append,add_rows]

theorem less_volume {a b : IDs} (nd : a.Nodup) (sub : a ⊆ b) {p : Nat → ℝ}
    (nonneg : ∀ x ∈ b, 0 ≤ p x) :
    (a.map p).sum ≤ (b.map p).sum := by
  induction a generalizing b with
  | nil => exact Blocks.sum_nonneg nonneg
  | cons x a ih =>
    obtain ⟨notin,rest⟩ := List.nodup_cons.mp nd
    have h : x ∈ b := sub List.mem_cons_self
    rw [permSum ((List.perm_cons_erase h).map p),List.map_cons,List.sum_cons,
      List.map_cons,List.sum_cons]
    apply add_le_add le_rfl
    apply ih rest
    · intro y hy
      have ne : y ≠ x := by rintro rfl; exact notin hy
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ hy))
    · exact fun y hy => nonneg y (List.erase_subset hy)

theorem optimal_from {k : Schema} {xs : List IDs} {p : Fees}
    (u : valid xs) (ord : LSM.Ordered k xs) (obs : Answers)
    (refresh : Refreshes k xs) (nonneg : Nonnegative xs p)
    {cmp : List Path.Frame} (cover : Raw.Covers xs cmp)
    {i n : Nat} (span : i+n = xs.length) :
    let ours := output k xs obs
    Continuum.buildFrom (some k) p i (Path.state ours i) (ours.drop i) ≤
      Continuum.buildFrom (some k) p i (Path.state cmp i) (cmp.drop i) ∧
    Path.reads (ours.drop i) ≤ Path.reads (cmp.drop i) := by
  let ours := output k xs obs
  have left : xs.length = ours.length := (certified u ord obs).1.1
  have right := cover.1
  induction n generalizing i with
  | zero =>
    have a : ours.drop i = [] := List.drop_of_length_le (by omega)
    have b : cmp.drop i = [] := List.drop_of_length_le (by omega)
    dsimp only
    rw [a,b]
    exact ⟨le_rfl,Nat.le_refl _⟩
  | succ n ih =>
    have hi : i < xs.length := by omega
    obtain ⟨paid,reads⟩ := ih (i:=i+1) (by omega)
    obtain ⟨nd,sub,read⟩ := forced_versions u ord obs refresh hi cover
    have cost := less_volume nd sub (p:=p i)
      (fun x hx => nonneg i hi x (changed_sub cover hi hx))
    have a := step_drop (cs:=ours) (i:=i) (by omega)
    have b := step_drop (cs:=cmp) (i:=i) (by omega)
    dsimp only
    rw [a,b,Continuum.buildFrom,Continuum.buildFrom,flatten_fee,flatten_fee]
    exact ⟨add_le_add cost paid,Nat.add_le_add read reads⟩

theorem optimal {k : Schema} {xs : List IDs} {p : Fees}
    (u : valid xs) (ord : LSM.Ordered k xs) (obs : Answers)
    (refresh : Refreshes k xs) (nonneg : Nonnegative xs p) :
    let cs := output k xs obs
    Raw.Covers xs cs ∧ ∀ cmp, Raw.Covers xs cmp →
      Continuum.cost (some k) p cs ≤ Continuum.cost (some k) p cmp := by
  refine ⟨(certified u ord obs).1,?_⟩
  intro cmp cover
  obtain ⟨a,b⟩ := optimal_from u ord obs refresh nonneg cover (Nat.zero_add xs.length)
  simp only [List.drop_zero,Path.state] at a b
  exact add_le_add a (Nat.cast_le.mpr b)

#print axioms Ticket.Dyadic.Latest.optimal
end Ticket.Dyadic.Latest
