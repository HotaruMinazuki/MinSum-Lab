import PrecisionCache

/-! A single pass through the current quotations, with stateful event
jumps and optional LSM projection. The deduction of equivalence does not
need any constraints on the raw quotes, or a known terminal horizon. -/
namespace Ticket.Dyadic.Cached
open Machine Machine.Raw Machine.Raw.Fractional

abbrev Mode := Option LSM.Schema

structure Cursor where
  controller : Live
  cache : Cache
  slots : List LSM.Slot
deriving Repr

def begin : Cursor := ⟨empty,initial,[]⟩

/-- Query this denominator after receiving the current batch and before
reading the quotations. Argument i is the zero-based step index. -/
def width (c : Cursor) (i : Nat) (fresh : IDs) :=
  request i (c.controller.seen ++ fresh)

def adjusted (mode : Mode) (ids : IDs) (fees : Nat → Fee) (x : Nat) : Fee :=
  match mode with
  | none => fees x
  | some k => if LSM.Fresh k ids x then fees x else {fees x with num := 0}

def liftSlots (mode : Mode) (ids : IDs) (old : List LSM.Slot) (bs : List Bank) :=
  match mode with
  | none => []
  | some k => LSM.evolve k ids old (cover bs)

/-- Persistent fields consist of the live pools, current quote materialization
and (only in the LSM case) current slots. The quotation function is transient. -/
def push (mode : Mode) (c : Cursor) (i : Nat) (fresh : IDs) (row : Nat → Nat) : Cursor :=
  let ids := c.controller.seen ++ fresh
  let cache := refresh c.cache i ids row
  let fees := adjusted mode ids (price cache row)
  let next := fastUpdate c.controller i fresh fees
  ⟨next,cache,liftSlots mode ids c.slots next.pools⟩

def display (mode : Mode) (c : Cursor) :=
  match mode with
  | none => cover c.controller.pools
  | some _ => LSM.display c.slots

def scan (mode : Mode) (obs : Answers) (c : Cursor) (i : Nat) : List IDs → List Path.Frame
  | [] => []
  | fresh::tail =>
    let next := push mode c i fresh (obs i)
    display mode next :: scan mode obs next (i+1) tail

def stream (xs : List IDs) (obs : Answers) := scan none obs begin 0 xs

def lsm (k : LSM.Schema) (xs : List IDs) (obs : Answers) := scan (some k) obs begin 0 xs

def source (mode : Mode) (xs : List IDs) (obs : Answers) : Tape :=
  match mode with
  | none => tape xs obs
  | some k => LSM.Stream.virtualPrice k xs (tape xs obs)

def translate (mode : Mode) (xs : List IDs) (i : Nat) (slots : List LSM.Slot)
    (fs : List Path.Frame) :=
  match mode with
  | none => fs
  | some k => LSM.projectFrom k xs i slots fs

def Good (xs : List IDs) (obs : Answers) (c : Cursor) (i : Nat) :=
  c.controller.seen = (xs.take i).flatten ∧ Ready xs obs c.cache i

theorem good_begin (xs : List IDs) (obs : Answers) : Good xs obs begin 0 :=
  ⟨by simp [begin,empty],ready_initial _ _⟩

theorem width_eq {xs : List IDs} {obs : Answers} {c : Cursor} {i : Nat}
    (ok : Good xs obs c i) (inside : i < xs.length) :
    width c i (get xs i) = den xs i := by
  rw [width,ok.1,arrived_step inside,request_den]

theorem size_bound (mode : Mode) (c : Cursor) (i : Nat) (fresh : IDs) (row : Nat → Nat) :
    (push mode c i fresh row).cache.prices.size ≤ (c.controller.seen ++ fresh).length :=
  refresh_size _ _ _ _

theorem push_eq {xs : List IDs} {obs : Answers} {c : Cursor} {i : Nat} (mode : Mode)
    (ok : Good xs obs c i) (inside : i < xs.length) :
    let next := push mode c i (get xs i) (obs i)
    Good xs obs next (i+1) ∧
    next.controller = fastUpdate c.controller i (get xs i) (source mode xs obs i) ∧
    next.slots = liftSlots mode (arrived xs i) c.slots next.controller.pools := by
  have seen : c.controller.seen ++ get xs i = arrived xs i := by
    rw [ok.1,arrived_step inside]
  have cached := ready_next ok.2
  have fees : adjusted mode (arrived xs i)
      (price (refresh c.cache i (arrived xs i) (obs i)) (obs i)) = source mode xs obs i := by
    rw [price_eq ok.2]
    cases mode <;> rfl
  simp only [push,seen,fees]
  exact ⟨⟨seen,cached⟩,trivial,trivial⟩

theorem scan_eq {xs rem : List IDs} {obs : Answers} {c : Cursor} {i : Nat} (mode : Mode)
    (ok : Good xs obs c i) (remaining : xs.drop i = rem) :
    scan mode obs c i rem =
      translate mode xs i c.slots (fastConsume (source mode xs obs) i c.controller rem) := by
  induction rem generalizing c i with
  | nil => cases mode <;> rfl
  | cons fresh rem ih =>
    have length := congrArg List.length remaining
    rw [List.length_drop,List.length_cons] at length
    have inside : i < xs.length := by omega
    rw [List.drop_eq_getElem_cons inside] at remaining
    obtain ⟨row,tail⟩ := List.cons.inj remaining
    have now : fresh = get xs i := by simp [Raw.get,inside,row]
    rw [now]
    obtain ⟨good,next,slots⟩ := push_eq mode ok inside
    rw [scan,fastConsume,ih good tail,← next]
    cases mode with
    | none => rfl
    | some k =>
      simp only [translate,display,LSM.projectFrom,slots,liftSlots]

theorem stream_eq (xs : List IDs) (obs : Answers) : stream xs obs = plan xs obs :=
  scan_eq none (good_begin xs obs) (List.drop_zero)

theorem lsm_eq (k : LSM.Schema) (xs : List IDs) (obs : Answers) :
    lsm k xs obs = physical k xs obs :=
  scan_eq (some k) (good_begin xs obs) (List.drop_zero)

theorem stream_causal {xs ys : List IDs} {obs data : Answers} {n : Nat}
    (u : valid xs) (v : valid ys) (lh : n ≤ xs.length) (rh : n ≤ ys.length)
    (same : xs.take n = ys.take n)
    (seen : ∀ i, i < n → ∀ x ∈ arrived xs i, obs i x = data i x) :
    (stream xs obs).take n = (stream ys data).take n := by
  rw [stream_eq,stream_eq]
  exact Dyadic.causal u v lh rh same seen

theorem lsm_causal {k l : LSM.Schema} {xs ys : List IDs} {obs data : Answers} {n : Nat}
    (u : valid xs) (v : valid ys) (lh : n ≤ xs.length) (rh : n ≤ ys.length)
    (same : xs.take n = ys.take n) (keys : ∀ i, i < n → LSM.Match k l (arrived xs i))
    (seen : ∀ i, i < n → ∀ x ∈ arrived xs i, obs i x = data i x) :
    (lsm k xs obs).take n = (lsm l ys data).take n := by
  rw [lsm_eq,lsm_eq]
  exact physical_causal u v lh rh same keys seen

#print axioms width_eq
#print axioms size_bound
#print axioms push_eq
#print axioms stream_eq
#print axioms lsm_eq
#print axioms stream_causal
#print axioms lsm_causal
end Ticket.Dyadic.Cached

