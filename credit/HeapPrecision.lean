import HeapLive
import StackPrecision

/-! The finite quotation cache, jump controller, deadline stack and
leftist heaps in one implementation. Output enumeration is explicit. -/
namespace Ticket.Dyadic.Heaped
open Machine

structure Cursor where
  live : Leftist.Controller
  cache : Cached.Cache
  slots : List LSM.Slot
deriving Repr

def begin : Cursor := ⟨Leftist.start,Cached.initial,[]⟩

def erase (c : Cursor) : Stacked.Cursor := ⟨c.live.stackState,c.cache,c.slots⟩

def width (c : Cursor) (i : Nat) (fresh : IDs) :=
  Cached.request i (c.live.seen ++ fresh)

def materialize (c : Cursor) (i : Nat) (fresh : IDs) (row : Nat → Nat) :=
  Cached.refresh c.cache i (c.live.seen ++ fresh) row

def decideStep (mode : Cached.Mode) (c : Cursor) (i : Nat) (fresh : IDs)
    (pay : Cached.Cache) : Cursor :=
  let ids := c.live.seen ++ fresh
  let fees := Cached.adjusted mode ids (Cached.lookup pay)
  let next := Leftist.next c.live i fresh fees
  let slots := match mode with
    | none => []
    | some k => LSM.evolve k ids c.slots (cover (Leftist.banks next.stack))
  ⟨next,pay,slots⟩

def step (mode : Cached.Mode) (c : Cursor) (i : Nat) (fresh : IDs) (row : Nat → Nat) :=
  decideStep mode c i fresh (materialize c i fresh row)

def display (mode : Cached.Mode) (c : Cursor) :=
  match mode with
  | none => cover (Leftist.banks c.live.stack)
  | some _ => LSM.display c.slots

def scan (mode : Cached.Mode) (obs : Answers) (c : Cursor) (i : Nat) :
    List IDs → List Path.Frame
  | [] => []
  | fresh::xs =>
    let next := step mode c i fresh (obs i)
    display mode next :: scan mode obs next (i+1) xs

def raw (xs : List IDs) (obs : Answers) := scan none obs begin 0 xs
def projected (k : LSM.Schema) (xs : List IDs) (obs : Answers) :=
  scan (some k) obs begin 0 xs

theorem width_eq (c : Cursor) (i : Nat) (fresh : IDs) :
    width c i fresh = Stacked.width (erase c) i fresh := rfl

theorem materialize_eq (c : Cursor) (i : Nat) (fresh : IDs) (row : Nat → Nat) :
    materialize c i fresh row = Stacked.materialize (erase c) i fresh row := rfl

theorem display_eq (mode : Cached.Mode) (c : Cursor) :
    display mode c = Stacked.display mode (erase c) := by cases mode <;> rfl

theorem decideStep_eq {c : Cursor} {i : Nat} {fresh : IDs}
    (ok : Leftist.Good i c.live) (nd : (c.live.seen ++ fresh).Nodup)
    (mode : Cached.Mode) (pay : Cached.Cache) :
    erase (decideStep mode c i fresh pay) = Stacked.decideStep mode (erase c) i fresh pay ∧
      Leftist.Good (i+1) (decideStep mode c i fresh pay).live := by
  let ids := c.live.seen ++ fresh
  let fees := Cached.adjusted mode ids (Cached.lookup pay)
  obtain ⟨move,valid⟩ := Leftist.next_eq ok nd fees
  refine ⟨?_,valid⟩
  let make := fun l : Stack.Controller =>
    Stacked.Cursor.mk l pay (Cached.liftSlots mode ids c.slots (Stack.unpack l.stack))
  have eq := congrArg make move
  cases mode <;> exact eq

theorem step_eq {c : Cursor} {i : Nat} {fresh : IDs}
    (ok : Leftist.Good i c.live) (nd : (c.live.seen ++ fresh).Nodup)
    (mode : Cached.Mode) (row : Nat → Nat) :
    erase (step mode c i fresh row) = Stacked.step mode (erase c) i fresh row ∧
      Leftist.Good (i+1) (step mode c i fresh row).live :=
  decideStep_eq ok nd mode _

theorem scan_eq {c : Cursor} {i : Nat} {xs : List IDs} (ok : Leftist.Good i c.live)
    (nd : (c.live.seen ++ xs.flatten).Nodup) (mode : Cached.Mode) (obs : Answers) :
    scan mode obs c i xs = Stacked.scan mode obs (erase c) i xs := by
  induction xs generalizing i c with
  | nil => rfl
  | cons fresh xs ih =>
    obtain ⟨now,tail⟩ := Leftist.split_ids nd
    obtain ⟨eq,good⟩ := step_eq ok now mode (obs i)
    rw [scan,Stacked.scan,ih good tail,display_eq,eq]

theorem raw_eq {xs : List IDs} (valid : Raw.valid xs) (obs : Answers) :
    raw xs obs = plan xs obs :=
  (scan_eq (c:=begin) (xs:=xs) Leftist.start_good valid none obs).trans
    (Stacked.raw_eq xs obs)

theorem projected_eq {xs : List IDs} (valid : Raw.valid xs) (k : LSM.Schema)
    (obs : Answers) : projected k xs obs = physical k xs obs :=
  (scan_eq (c:=begin) (xs:=xs) Leftist.start_good valid (some k) obs).trans
    (Stacked.projected_eq k xs obs)

theorem raw_causal {xs ys : List IDs} {obs data : Answers} {n : Nat}
    (u : Raw.valid xs) (v : Raw.valid ys) (lh : n ≤ xs.length) (rh : n ≤ ys.length)
    (same : xs.take n = ys.take n)
    (seen : ∀ i, i < n → ∀ x ∈ Raw.arrived xs i, obs i x = data i x) :
    (raw xs obs).take n = (raw ys data).take n := by
  rw [raw_eq u,raw_eq v]
  exact Dyadic.causal u v lh rh same seen

theorem projected_causal {k l : LSM.Schema} {xs ys : List IDs} {obs data : Answers} {n : Nat}
    (u : Raw.valid xs) (v : Raw.valid ys) (lh : n ≤ xs.length) (rh : n ≤ ys.length)
    (same : xs.take n = ys.take n) (keys : ∀ i, i < n → LSM.Match k l (Raw.arrived xs i))
    (seen : ∀ i, i < n → ∀ x ∈ Raw.arrived xs i, obs i x = data i x) :
    (projected k xs obs).take n = (projected l ys data).take n := by
  rw [projected_eq u,projected_eq v]
  exact physical_causal u v lh rh same keys seen

#print axioms decideStep_eq
#print axioms raw_eq
#print axioms projected_eq
#print axioms raw_causal
#print axioms projected_causal
end Ticket.Dyadic.Heaped

