import PrecisionSupport

/-! Two separate interfaces for the current price pass and the decision.
'decideStep' has no quotation oracle. It receives only a finite table.
The stored cursor has no previous rows. -/
namespace Ticket.Dyadic.Cached
open Machine Machine.Raw Machine.Raw.Fractional

def materialize (c : Cursor) (i : Nat) (fresh : IDs) (row : Nat → Nat) :=
  refresh c.cache i (c.controller.seen ++ fresh) row

def lookup (a : Cache) (x : Nat) : Fee := ⟨a.prices[x]?.getD 0,a.width,a.positive⟩

def decideStep (mode : Mode) (c : Cursor) (i : Nat) (fresh : IDs) (a : Cache) : Cursor :=
  let ids := c.controller.seen ++ fresh
  let next := fastUpdate c.controller i fresh (adjusted mode ids (lookup a))
  ⟨next,a,liftSlots mode ids c.slots next.pools⟩

def step (mode : Mode) (c : Cursor) (i : Nat) (fresh : IDs) (row : Nat → Nat) :=
  decideStep mode c i fresh (materialize c i fresh row)

def runTable (mode : Mode) (obs : Answers) (c : Cursor) (i : Nat) : List IDs → List Path.Frame
  | [] => []
  | fresh::tail =>
    let next := step mode c i fresh (obs i)
    display mode next :: runTable mode obs next (i+1) tail

def raw (xs : List IDs) (obs : Answers) := runTable none obs begin 0 xs
def projected (k : LSM.Schema) (xs : List IDs) (obs : Answers) :=
  runTable (some k) obs begin 0 xs

theorem ready_table {xs : List IDs} {obs : Answers} {c : Cursor} {i : Nat}
    (ok : Good xs obs c i) (inside : i < xs.length) :
    let a := materialize c i (get xs i) (obs i)
    a.width = den xs i ∧ a.prices.size ≤ (arrived xs i).length ∧
    ∀ x : Nat, a.prices[x]? = if x ∈ arrived xs i then some (clip xs obs i x) else none := by
  simp only [materialize,ok.1,arrived_step inside]
  exact ⟨rfl,refresh_size _ _ _ _,fun x => by rw [refresh_get,restrict_eq ok.2]⟩

theorem lookup_seen {c : Cursor} {i x : Nat} {fresh : IDs} {row : Nat → Nat}
    (seen : x ∈ c.controller.seen ++ fresh) :
    let a := materialize c i fresh row
    lookup a x = price a row x := by
  simp only [lookup,price,materialize,refresh_get,if_pos seen]
  rfl

theorem step_eq {c : Cursor} (mode : Mode) (i : Nat) (fresh : IDs) (row : Nat → Nat)
    (old : Supported c.controller) :
    Supported (step mode c i fresh row).controller ∧
    step mode c i fresh row = push mode c i fresh row := by
  let ids := c.controller.seen ++ fresh
  let a := materialize c i fresh row
  have same : ∀ x ∈ ids, adjusted mode ids (lookup a) x = adjusted mode ids (price a row) x := by
    intro x hx
    have eq : lookup a x = price a row x := lookup_seen hx
    cases mode <;> simp only [adjusted,eq]
  obtain ⟨support,eq⟩ := update_local (i:=i) old same
  refine ⟨support,?_⟩
  change Cursor.mk (fastUpdate c.controller i fresh (adjusted mode ids (lookup a))) a
    (liftSlots mode ids c.slots (fastUpdate c.controller i fresh
      (adjusted mode ids (lookup a))).pools) = _
  rw [eq]
  rfl

theorem table_good {xs : List IDs} {obs : Answers} {c : Cursor} {i : Nat}
    (mode : Mode) (old : Supported c.controller)
    (ok : Good xs obs c i) (inside : i < xs.length) :
    let next := step mode c i (get xs i) (obs i)
    Supported next.controller ∧ Good xs obs next (i+1) := by
  obtain ⟨support,eq⟩ := step_eq mode i (get xs i) (obs i) old
  exact ⟨support,eq.symm ▸ (push_eq mode ok inside).1⟩

theorem runTable_eq (mode : Mode) (obs : Answers) (c : Cursor) (i : Nat)
    (xs : List IDs) (old : Supported c.controller) :
    runTable mode obs c i xs = scan mode obs c i xs := by
  induction xs generalizing c i with
  | nil => rfl
  | cons fresh tail ih =>
    obtain ⟨support,eq⟩ := step_eq mode i fresh (obs i) old
    rw [runTable,scan,ih _ _ support,eq]

theorem raw_eq (xs : List IDs) (obs : Answers) :
    raw xs obs = plan xs obs :=
  (runTable_eq none obs begin 0 xs (by intro x hx; contradiction)).trans (stream_eq xs obs)

theorem projected_eq (k : LSM.Schema) (xs : List IDs) (obs : Answers) :
    projected k xs obs = physical k xs obs :=
  (runTable_eq (some k) obs begin 0 xs (by intro x hx; contradiction)).trans (lsm_eq k xs obs)

theorem raw_causal {xs ys : List IDs} {obs data : Answers} {n : Nat}
    (u : valid xs) (v : valid ys) (lh : n ≤ xs.length) (rh : n ≤ ys.length)
    (same : xs.take n = ys.take n)
    (seen : ∀ i, i < n → ∀ x ∈ arrived xs i, obs i x = data i x) :
    (raw xs obs).take n = (raw ys data).take n := by
  rw [raw_eq,raw_eq]
  exact Dyadic.causal u v lh rh same seen

theorem projected_causal {k l : LSM.Schema} {xs ys : List IDs} {obs data : Answers} {n : Nat}
    (u : valid xs) (v : valid ys) (lh : n ≤ xs.length) (rh : n ≤ ys.length)
    (same : xs.take n = ys.take n) (keys : ∀ i, i < n → LSM.Match k l (arrived xs i))
    (seen : ∀ i, i < n → ∀ x ∈ arrived xs i, obs i x = data i x) :
    (projected k xs obs).take n = (projected l ys data).take n := by
  rw [projected_eq,projected_eq]
  exact physical_causal u v lh rh same keys seen

#print axioms ready_table
#print axioms step_eq
#print axioms table_good
#print axioms raw_eq
#print axioms projected_eq
#print axioms raw_causal
#print axioms projected_causal
end Ticket.Dyadic.Cached

