import Clipped

/-! Materialized clipped price cache. It stores exactly the most recent
numerator per arrived version, with one common previous denominator.
No old quotation function or recursive clipping history is retained. -/
namespace Ticket.Dyadic.Cached
open Machine Machine.Raw Machine.Raw.Fractional

abbrev Table := Std.HashMap Nat Nat

def fill (ids : IDs) (f : Nat → Nat) (start : Table) : Table :=
  ids.foldl (fun table x => table.insert x (f x)) start

theorem get_fill (ids : IDs) (f : Nat → Nat) (start : Table) (x : Nat) :
    (fill ids f start)[x]? = if x ∈ ids then some (f x) else start[x]? := by
  induction ids generalizing start with
  | nil => simp [fill]
  | cons y ys ih =>
    change (fill ys f (start.insert y (f y)))[x]? = _
    rw [ih,Std.HashMap.getElem?_insert]
    by_cases same : x = y
    · subst x
      simp
    · simp [same,Ne.symm same]

theorem fill_size (ids : IDs) (f : Nat → Nat) (start : Table) :
    (fill ids f start).size ≤ start.size + ids.length := by
  induction ids generalizing start with
  | nil => exact Nat.le_refl _
  | cons y ys ih =>
    change (fill ys f (start.insert y (f y))).size ≤ _
    have h := ih (start.insert y (f y))
    have add : (start.insert y (f y)).size ≤ start.size + 1 := Std.HashMap.size_insert_le
    rw [List.length_cons]
    omega

structure Cache where
  width : Nat
  positive : 0 < width
  prices : Table
deriving Repr

def initial : Cache := ⟨1,Nat.zero_lt_one,∅⟩

/-- Current requested denominator, computable before observing quotations. -/
def request (i : Nat) (ids : IDs) :=
  2 ^ ((10 * (ids.length+1) * (i+1) * (i+2)).log2 + 1)

theorem request_pos (i : Nat) (ids : IDs) : 0 < request i ids :=
  Nat.pow_pos (by decide)

theorem request_den (xs : List IDs) (i : Nat) : request i (arrived xs i) = den xs i := rfl

def restrict (c : Cache) (d : Nat) (row : Nat → Nat) (x : Nat) :=
  match c.prices[x]? with
  | none => row x + 1
  | some old => min (row x + 1) (old * (d/c.width))

def refresh (c : Cache) (i : Nat) (ids : IDs) (row : Nat → Nat) : Cache :=
  let d := request i ids
  ⟨d,request_pos i ids,fill ids (restrict c d row) ∅⟩

theorem refresh_get (c : Cache) (i : Nat) (ids : IDs) (row : Nat → Nat) (x : Nat) :
    (refresh c i ids row).prices[x]? =
      if x ∈ ids then some (restrict c (request i ids) row x) else none := by
  simp [refresh,get_fill]

theorem refresh_size (c : Cache) (i : Nat) (ids : IDs) (row : Nat → Nat) :
    (refresh c i ids row).prices.size ≤ ids.length := by
  have h := fill_size ids (restrict c (request i ids) row) ∅
  simpa [refresh] using h

/-- On a previously unseen ID the clipped formula is the raw upper
quotation. The fallback extends the current finite cache to a total price
function, making function equality possible even outside the reached IDs. -/
def price (c : Cache) (row : Nat → Nat) (x : Nat) : Fee :=
  ⟨match c.prices[x]? with
    | some n => n
    | none => row x + 1,
    c.width,c.positive⟩

def Ready (xs : List IDs) (obs : Answers) (c : Cache) : Nat → Prop
  | 0 => ∀ x : Nat, c.prices[x]? = none
  | i+1 => c.width = den xs i ∧
      ∀ x : Nat, c.prices[x]? = if x ∈ arrived xs i then some (clip xs obs i x) else none

theorem ready_initial (xs : List IDs) (obs : Answers) : Ready xs obs initial 0 := by
  simp [Ready,initial]

theorem restrict_eq {xs : List IDs} {obs : Answers} {c : Cache} {i : Nat}
    (prev : Ready xs obs c i) (x : Nat) :
    restrict c (request i (arrived xs i)) (obs i) x = clip xs obs i x := by
  rw [request_den]
  cases i with
  | zero =>
    rw [Ready] at prev
    simp [restrict,prev x,clip]
  | succ i =>
    rw [Ready] at prev
    simp only [restrict,prev.1,prev.2 x,clip]
    by_cases here : x ∈ arrived xs i <;> simp [here]

theorem ready_next {xs : List IDs} {obs : Answers} {c : Cache} {i : Nat}
    (prev : Ready xs obs c i) :
    Ready xs obs (refresh c i (arrived xs i) (obs i)) (i+1) := by
  rw [Ready]
  exact ⟨rfl,fun x => by rw [refresh_get,restrict_eq prev]⟩

theorem unseen {xs : List IDs} {obs : Answers} {i x : Nat}
    (absent : x ∉ arrived xs i) : clip xs obs i x = obs i x + 1 := by
  cases i with
  | zero => rfl
  | succ i =>
    have old : x ∉ arrived xs i := fun h => absent (LSM.grow (Nat.le_succ i) h)
    rw [clip,if_neg old]

theorem price_eq {xs : List IDs} {obs : Answers} {c : Cache} {i : Nat}
    (prev : Ready xs obs c i) :
    price (refresh c i (arrived xs i) (obs i)) (obs i) = tape xs obs i := by
  funext x
  rw [price,refresh_get,restrict_eq prev]
  by_cases here : x ∈ arrived xs i
  · rw [if_pos here]
    rfl
  · rw [if_neg here,tape,unseen here]
    rfl

#print axioms refresh_size
#print axioms ready_next
#print axioms price_eq
end Ticket.Dyadic.Cached

