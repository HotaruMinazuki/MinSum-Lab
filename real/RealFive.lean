import Approx

/-!
A deterministic, noncomputable online strategy for arbitrary real inputs.
The selection uses ordinary classical choice on a finite set of outcomes
recurring along an unbounded sequence of integer resolutions. Each finite
prefix has its own unbounded sequence. There is no uniform rounding error.
-/
namespace Ticket.Continuum
open Machine Machine.Raw
noncomputable section

def Ordered (k : Mode) (xs : List IDs) :=
  match k with
  | none => True
  | some s => LSM.Ordered s xs

def Match (k l : Mode) (u : IDs) :=
  match k,l with
  | none,none => True
  | some s,some t => LSM.Match s t u
  | _,_ => False

def resolutions (k : Mode) (xs : List IDs) (p : Fees) (fall : Falling xs p) : Compact.Tape :=
  fun j =>
    match k with
    | none => schedule (dynamic xs (approx (j+1) p) (approx_falling fall (j+1))) xs
        (j+1) (Nat.zero_lt_succ j)
    | some s => LSM.algorithm s xs (approx (j+1) p) (approx_falling fall (j+1))
        (j+1) (Nat.zero_lt_succ j)

/-- The j-th run sees only the current, floored prices. -/
theorem each {k : Mode} {xs : List IDs} {p : Fees} (fall : Falling xs p)
    (unique : valid xs) (ord : Ordered k xs) (j : Nat) :
    Raw.Covers xs (resolutions k xs p fall j) ∧ ∀ cmp, Raw.Covers xs cmp →
      units k (approx (j+1) p) (j+1) (resolutions k xs p fall j) ≤
      5 * units k (approx (j+1) p) (j+1) cmp := by
  have pos := Nat.zero_lt_succ j
  cases k with
  | none =>
    let a := dynamic xs (approx (j+1) p) (approx_falling fall (j+1))
    obtain ⟨ok,bound⟩ := five_decreasing _ _ (approx_falling fall (j+1)) _ pos unique
    refine ⟨ok,?_⟩
    intro cmp cover
    change units none a.price (j+1) _ ≤ 5 * units none a.price (j+1) cmp
    rw [additive,additive]
    exact bound cmp cover
  | some s =>
    obtain ⟨ok,bound⟩ := LSM.five s _ _ (approx_falling fall (j+1)) _ pos unique ord
    refine ⟨ok,?_⟩
    intro cmp cover
    rw [lsm,lsm]
    exact bound cmp cover

/-- This is a function of the input alone. There is no comparator argument. -/
def algorithm (k : Mode) (xs : List IDs) (p : Fees) (fall : Falling xs p) :=
  Compact.output (resolutions k xs p fall) xs.length

def Competitive (k : Mode) (xs : List IDs) (p : Fees) (alg : List Path.Frame) :=
  Raw.Covers xs alg ∧ ∀ cmp, Raw.Covers xs cmp → cost k p alg ≤ 5 * cost k p cmp

theorem five (k : Mode) (xs : List IDs) (p : Fees) (fall : Falling xs p)
    (nonneg : Nonnegative xs p) (unique : valid xs) (ord : Ordered k xs) :
    Competitive k xs p (algorithm k xs p fall) := by
  obtain ⟨ok,many⟩ := Compact.extract (fun j => (each fall unique ord j).1)
  refine ⟨ok,?_⟩
  intro cmp cover
  apply close_gap nonneg k ok cover
  intro b
  obtain ⟨j,hj,eq⟩ := many b
  refine ⟨j,hj,?_⟩
  have bound := (each fall unique ord j).2 cmp cover
  rw [eq] at bound
  exact bound

/-- Full prefix independence, including schemas that agree only on
observed versions, and arbitrary future prices and input lengths. -/
theorem causal {k l : Mode} {xs ys : List IDs} {p r : Fees}
    {left : Falling xs p} {right : Falling ys r} {n : Nat}
    (u : valid xs) (v : valid ys) (lh : n ≤ xs.length) (rh : n ≤ ys.length)
    (same : xs.take n = ys.take n)
    (keys : ∀ i, i < n → Match k l (arrived xs i))
    (seen : ∀ i, i < n → ∀ x ∈ arrived xs i, p i x = r i x) :
    (algorithm k xs p left).take n = (algorithm l ys r right).take n := by
  rw [algorithm,algorithm,Compact.prefix_eq _ lh,Compact.prefix_eq _ rh]
  apply Compact.causal
  intro j
  have pos := Nat.zero_lt_succ j
  cases k with
  | none =>
    cases l with
    | none =>
      apply Raw.dynamic_endpoint (left:=approx_falling left (j+1))
        (right:=approx_falling right (j+1)) pos u lh rh same
      intro i hi x hx
      simp only [approx,seen i hi x hx]
    | some t =>
      cases n with
      | zero => rfl
      | succ n => exact False.elim (keys 0 (Nat.zero_lt_succ n))
  | some s =>
    cases l with
    | none =>
      cases n with
      | zero => rfl
      | succ n => exact False.elim (keys 0 (Nat.zero_lt_succ n))
    | some t =>
      apply LSM.causal (first:=approx_falling left (j+1))
        (second:=approx_falling right (j+1)) pos pos u v lh rh same keys
      intro i hi x hx
      simp only [approx,seen i hi x hx]

theorem five_decreasing (xs : List IDs) (p : Fees) (fall : Falling xs p)
    (nonneg : Nonnegative xs p) (unique : valid xs) :
    Competitive none xs p (algorithm none xs p fall) :=
  five _ _ _ _ nonneg unique trivial

theorem five_fixed (xs : List IDs) (w : Nat → ℝ)
    (nonneg : ∀ x, 0 ≤ w x) (unique : valid xs) :
    Competitive none xs (fun _ => w)
      (algorithm none xs (fun _ => w) (fun _ _ _ => le_rfl)) :=
  five_decreasing _ _ _ (fun _ _ x _ => nonneg x) unique

theorem five_lsm (s : LSM.Schema) (xs : List IDs) (p : Fees) (fall : Falling xs p)
    (nonneg : Nonnegative xs p) (unique : valid xs) (ord : LSM.Ordered s xs) :
    Competitive (some s) xs p (algorithm (some s) xs p fall) :=
  five _ _ _ _ nonneg unique ord

#print axioms Ticket.Continuum.five
#print axioms Ticket.Continuum.causal
#print axioms Ticket.Continuum.five_fixed
#print axioms Ticket.Continuum.five_decreasing
#print axioms Ticket.Continuum.five_lsm
end
end Ticket.Continuum
