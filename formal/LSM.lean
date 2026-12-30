import LSMCost
import Rational

/-!
The executable LSM schedule, its competitive ratio, and online causality.
All comparisons below are against arbitrary set covers of version IDs.
-/
namespace Ticket.LSM
open Machine Machine.Raw

def plan (k : Schema) (xs : List IDs) (p : Nat → Nat → Nat)
    (fall : Falling xs p) (q : Nat) (pos : 0 < q) :=
  schedule (dynamic xs (down k xs p) (dropping k fall)) xs q pos

def algorithm (k : Schema) (xs : List IDs) (p : Nat → Nat → Nat)
    (fall : Falling xs p) (q : Nat) (pos : 0 < q) :=
  project k xs (plan k xs p fall q pos)

/-- An arbitrary competitive bound on the virtual path transfers with
no loss, using local rather than global pricing on both physical paths. -/
theorem transfer {k : Schema} {xs : List IDs} {p : Nat → Nat → Nat}
    (ord : Ordered k xs) (unique : valid xs) (fall : Falling xs p)
    {q a b : Nat} {cs : List Path.Frame} (good : Raw.Covers xs cs)
    (bound : ∀ cmp, Raw.Covers xs cmp →
      a*Raw.score (dynamic xs (down k xs p) (dropping k fall)) q cs ≤
      b*Raw.score (dynamic xs (down k xs p) (dropping k fall)) q cmp) :
    Raw.Covers xs (project k xs cs) ∧ ∀ cmp, Raw.Covers xs cmp →
      a*score k p q (project k xs cs) ≤ b*score k p q cmp := by
  obtain ⟨ok,write,read⟩ := projection ord unique fall good
  refine ⟨ok,?_⟩
  intro cmp hc
  exact Nat.le_trans (Nat.mul_le_mul_left a (Nat.add_le_add write (Nat.mul_le_mul_right q read)))
    (Nat.le_trans (bound cmp hc) (Nat.mul_le_mul_left b
      (Nat.add_le_add (comparison (k:=k) fall hc) (Nat.le_refl _))))

theorem five (k : Schema) (xs : List IDs) (p : Nat → Nat → Nat)
    (fall : Falling xs p) (q : Nat) (pos : 0 < q)
    (unique : valid xs) (ord : Ordered k xs) :
    Raw.Covers xs (algorithm k xs p fall q pos) ∧ ∀ cmp, Raw.Covers xs cmp →
      score k p q (algorithm k xs p fall q pos) ≤ 5 * score k p q cmp := by
  obtain ⟨ok,cost⟩ := five_decreasing xs (down k xs p) (dropping k fall) q pos unique
  have h := transfer ord unique fall (a:=1) (b:=5) (q:=q) ok
    (by simpa only [Nat.one_mul] using cost)
  simpa only [Nat.one_mul] using h

/-- No key or timestamp outside the observed versions must be known. -/
def Match (k l : Schema) (u : IDs) :=
  ∀ x ∈ u, k.key x = l.key x ∧ k.stamp x = l.stamp x

theorem fresh_eq {k l : Schema} {u : IDs} (same : Match k l u) {x : Nat} (hx : x ∈ u) :
    Fresh k u x ↔ Fresh l u x := by
  unfold Fresh
  have ⟨key,stamp⟩ := same x hx
  constructor
  · intro h y hy
    obtain ⟨ky,sy⟩ := same y hy
    simpa only [key,stamp,ky,sy] using h y hy
  · intro h y hy
    obtain ⟨ky,sy⟩ := same y hy
    simpa only [key,stamp,ky,sy] using h y hy

theorem frozen_eq {k l : Schema} {u f : IDs} (same : Match k l u) (sub : f ⊆ u) :
    frozen k u f = frozen l u f := by
  unfold frozen
  apply List.filter_congr
  intro x hx
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨y,hy,live,key⟩
    exact ⟨y,hy,(fresh_eq same (sub hy)).mp live,
      (same x hx).1.symm.trans (key.trans (same y (sub hy)).1)⟩
  · rintro ⟨y,hy,live,key⟩
    exact ⟨y,hy,(fresh_eq same (sub hy)).mpr live,
      (same x hx).1.trans (key.trans (same y (sub hy)).1.symm)⟩

theorem evolved_eq {k l : Schema} {u : IDs} {c : Path.Frame} (same : Match k l u)
    (sub : ∀ f ∈ c, f ⊆ u) (r : List Slot) :
    evolve k u r c = evolve l u r c := by
  apply List.map_congr_left
  intro f hf
  simp only [attach,frozen_eq same (sub f hf)]

theorem arrived_eq {xs ys : List IDs} {n i : Nat}
    (same : xs.take n = ys.take n) (lt : i < n) : arrived xs i = arrived ys i := by
  have e := congrArg (List.take (i+1)) same
  simp only [List.take_take,Nat.min_eq_left (show i+1 ≤ n from lt)] at e
  exact congrArg List.flatten e

theorem projection_causal {k l : Schema} {xs ys : List IDs} {n i m : Nat}
    {cs ds : List Path.Frame} {r : List Slot} {s : Path.Input}
    (born : s.born = birth xs) (good : Path.OriginalFrom s i cs)
    (same : xs.take n = ys.take n) (matchAt : ∀ j, j < n → Match k l (arrived xs j))
    (enough : n ≤ xs.length) (within : i+m ≤ n) (eq : cs.take m = ds.take m) :
    (projectFrom k xs i r cs).take m = (projectFrom l ys i r ds).take m := by
  induction m generalizing i cs ds r with
  | zero => rfl
  | succ m ih =>
    cases cs with
    | nil =>
      cases ds with
      | nil => rfl
      | cons d ds => simp at eq
    | cons c cs =>
      cases ds with
      | nil => simp at eq
      | cons d ds =>
        rw [List.take_succ_cons,List.take_succ_cons,List.cons.injEq] at eq
        obtain ⟨rfl,e⟩ := eq
        obtain ⟨head,tail⟩ := good
        have sub := subset_frame born (by omega) head
        have here : i < n := by omega
        simp only [projectFrom,List.take_succ_cons,← arrived_eq same here,
          evolved_eq (matchAt i here) sub]
        exact congrArg (List.cons _) (ih tail (by omega) e)

/-- Even the denominators can differ. All observed fractions must agree,
including any decreases in the prefix. The suffixes are unconstrained. -/
theorem causal {k l : Schema} {xs ys : List IDs} {p r : Nat → Nat → Nat}
    {first : Falling xs p} {second : Falling ys r} {q d n : Nat}
    (pos : 0 < q) (up : 0 < d) (u : valid xs) (v : valid ys)
    (lh : n ≤ xs.length) (rh : n ≤ ys.length) (same : xs.take n = ys.take n)
    (keys : ∀ i, i < n → Match k l (arrived xs i))
    (seen : ∀ i, i < n → ∀ x ∈ arrived xs i, p i x*d = r i x*q) :
    (algorithm k xs p first q pos).take n =
    (algorithm l ys r second d up).take n := by
  have good := (five_decreasing xs (down k xs p) (dropping k first) q pos u).1
  have source := (dynamic_original (fall:=dropping k first)).mpr good
  apply projection_causal rfl source.2 same keys lh (by omega)
  apply Raw.rational_endpoint (left:=dropping k first) (right:=dropping l second) pos up u v lh rh same
  intro i hi x hx
  unfold down charge
  simp only [← arrived_eq same hi,fresh_eq (keys i hi) hx]
  split
  · exact seen i hi x hx
  · simp

#print axioms Ticket.LSM.transfer
#print axioms Ticket.LSM.five
#print axioms Ticket.LSM.causal
end Ticket.LSM
