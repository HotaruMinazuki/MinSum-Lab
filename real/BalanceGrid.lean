import TrimLSM
import RealFive

/-! Real prices, including zero after any update. At scale q the
implementation pays for adding one extra unit to the virtual weight of
each version. For any fixed comparison, its number of written entries
is finite. No bound on how many times the algorithm may write is used. -/
namespace Ticket.Threshold.Balanced
open Machine Machine.Raw Continuum
noncomputable section

def grid (k : Mode) (xs : List IDs) (p : Fees) (q : Nat) :=
  match k with
  | none => Changing.compute xs (approx q p) q
  | some s => Changing.physical s xs (approx q p) q

def tape (k : Mode) (xs : List IDs) (p : Fees) : Compact.Tape :=
  fun j => grid k xs p (j+1)

def select (k : Mode) (xs : List IDs) (p : Fees) := Compact.output (tape k xs p) xs.length

abbrev path := List Path.Frame
def W (k : Mode) (p : Fees) (cs : path) := buildFrom k p 0 [] cs
def B (k : Mode) (p : Fees) (q : Nat) (cs : path) :=
  buildFrom k (approx q p) 0 [] cs

theorem count_entries (prev : Path.Frame) (i : Nat) (cs : path) :
    Changing.entries i prev cs = Continuum.entries i prev cs := by
  induction cs generalizing i prev with
  | nil => rfl
  | cons c cs ih => rw [Changing.entries,Continuum.entries,ih]

variable {k l : Mode} {xs ys : List IDs} {p r : Fees} {q n : Nat}

theorem each (nz : 0<q) (fall : Continuum.Falling xs p)
    (u : valid xs) (ord : Continuum.Ordered k xs) :
    let out := grid k xs p q
    Raw.Covers xs out ∧ ∀ cmp, Raw.Covers xs cmp →
      B k p q out + Path.reads out*q ≤
        4 * (B k p q cmp + entries 0 [] cmp) + 3 * (Path.reads cmp*q) ∧
      B k p q out ≤ 3 * (B k p q cmp + entries 0 [] cmp) + 2 * (Path.reads cmp*q) := by
  have d : Raw.Falling xs (approx q p) := approx_falling fall q
  cases k with
  | none =>
    obtain ⟨ok,all⟩ := Changing.comparison nz u d
    refine ⟨ok,?_⟩
    intro cmp covers
    have eq (cs : path) : B none p q cs = Path.build (dynamic xs (approx q p) d) cs :=
      additive_from (dynamic xs (approx q p) d) 0 [] cs
    simp only [eq,grid]
    rw [← count_entries]
    exact all cmp covers
  | some s =>
    obtain ⟨ok,all⟩ := Changing.projected (k:=s) nz ord u d
    refine ⟨ok,?_⟩
    intro cmp covers
    simp only [B,grid,lsm_from,← count_entries]
    exact all cmp covers

theorem causal (u : valid xs) (fall : Continuum.Falling xs p)
    (lh : n ≤ xs.length) (rh : n ≤ ys.length) (same : xs.take n = ys.take n)
    (keys : ∀ i, i<n → Match k l (arrived xs i))
    (seen : ∀ i, i<n → ∀ x ∈ arrived xs i, p i x=r i x) :
    (select k xs p).take n = (select l ys r).take n := by
  rw [select,select,Compact.prefix_eq _ lh,Compact.prefix_eq _ rh]
  apply Compact.causal
  intro j
  have nz := Nat.zero_lt_succ j
  have eq : ∀ i, i<n → ∀ x ∈ arrived xs i, approx (j+1) p i x=approx (j+1) r i x := by
    intro i hi x hx
    simp only [approx,seen i hi x hx]
  cases k <;> cases l
  · exact Changing.causal nz lh rh same eq
  · cases n with
    | zero => rfl
    | succ n => exact False.elim (keys 0 (Nat.zero_lt_succ n))
  · cases n with
    | zero => rfl
    | succ n => exact False.elim (keys 0 (Nat.zero_lt_succ n))
  · exact Changing.projected_causal nz u (approx_falling fall _) lh rh same keys eq

theorem gap (k : Mode) (nn : Nonnegative xs p) (q : Nat) {cs : path} (c : Raw.Covers xs cs) :
    Gap q (B k p q cs) (W k p cs) (entries 0 [] cs) := by
  have a := (fixed_original (weight:=fun _ => 0)).mpr c
  exact build_gap nn k q rfl [] (by rw [Nat.zero_add,c.1]) a.2

theorem limit {a b : path} (nn : Nonnegative xs p) (coverA : Raw.Covers xs a)
    (coverB : Raw.Covers xs b) (r : Nat) (small : r ≤ 1)
    (often : Compact.Frequent (fun j =>
      B k p (j+1) a + r*(Path.reads a*(j+1)) ≤
      (3+r)*(B k p (j+1) b+entries 0 [] b) + (2+r)*(Path.reads b*(j+1)))) :
    W k p a + (r : ℝ)*Path.reads a ≤ (3+(r : ℝ))*W k p b + (2+(r : ℝ))*Path.reads b := by
  by_contra! bad
  let δ := W k p a + (r : ℝ)*Path.reads a -
    ((3+(r : ℝ))*W k p b + (2+(r : ℝ))*Path.reads b)
  have pos : 0 < δ := sub_pos.mpr bad
  obtain ⟨m,large⟩ := exists_nat_gt (((entries 0 [] a : ℝ) + 4*(entries 0 [] b : ℝ))/δ)
  obtain ⟨j,hj,le⟩ := often m
  have scale : (m : ℝ) ≤ ((j+1 : Nat) : ℝ) := Nat.cast_le.mpr (by omega)
  have tiny := (div_lt_iff₀ pos).mp (lt_of_lt_of_le large scale)
  have up := (gap k nn (j+1) coverA).2
  have lo := (gap k nn (j+1) coverB).1
  have step := (Nat.cast_le (α:=ℝ)).mpr le
  unfold δ at tiny
  have er : r=0 ∨ r=1 := by omega
  rcases er with h|h <;> subst r <;>
    push_cast at tiny step up lo <;> linarith only [up,lo,tiny,step]

theorem separate (fall : Continuum.Falling xs p) (nn : Nonnegative xs p)
    (u : valid xs) (ord : Continuum.Ordered k xs) :
    let out := select k xs p
    Raw.Covers xs out ∧ ∀ cmp, Raw.Covers xs cmp →
      W k p out + (Path.reads out : ℝ) ≤ 4 * W k p cmp + 3 * (Path.reads cmp : ℝ) ∧
      W k p out ≤ 3 * W k p cmp + 2 * (Path.reads cmp : ℝ) := by
  obtain ⟨ok,many⟩ := Compact.extract (t:=tape k xs p)
    (fun j => (each (Nat.zero_lt_succ j) fall u ord).1)
  refine ⟨ok,?_⟩
  intro cmp cover
  have any (r : Nat) (small : r≤1) := limit (k:=k) nn ok cover r small (by
    intro m
    obtain ⟨j,hj,eq⟩ := many m
    have step := (each (Nat.zero_lt_succ j) fall u ord).2 cmp cover
    change grid k xs p (j+1) = _ at eq
    rw [eq] at step
    refine ⟨j,hj,?_⟩
    have er : r=0 ∨ r=1 := by omega
    rcases er with h|h
    · subst r
      simpa only [Nat.zero_mul,Nat.add_zero] using step.2
    · subst r
      simpa only [Nat.one_mul] using step.1)
  constructor
  · have h := any 1 (by decide)
    norm_num at h
    exact h
  · have h := any 0 (by decide)
    norm_num at h
    exact h

#print axioms each
#print axioms causal
#print axioms limit
#print axioms separate
end
end Ticket.Threshold.Balanced
