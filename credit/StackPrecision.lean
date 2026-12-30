import StackLive
import PrecisionTable

/-! Finite quotation cache and deadline stack in the same controller. -/
namespace Ticket.Dyadic.Stacked
open Machine

structure Cursor where
  live : Stack.Controller
  cache : Cached.Cache
  slots : List LSM.Slot
deriving Repr

def begin : Cursor := ⟨Stack.start,Cached.initial,[]⟩

/-- 'erase' is only the proof relation to the list implementation. -/
def erase (c : Cursor) : Cached.Cursor := ⟨c.live.live,c.cache,c.slots⟩

def width (c : Cursor) (i : Nat) (fresh : IDs) :=
  Cached.request i (c.live.seen ++ fresh)

def materialize (c : Cursor) (i : Nat) (fresh : IDs) (row : Nat → Nat) :=
  Cached.refresh c.cache i (c.live.seen ++ fresh) row

def decideStep (mode : Cached.Mode) (c : Cursor) (i : Nat) (fresh : IDs)
    (pay : Cached.Cache) : Cursor :=
  let ids := c.live.seen ++ fresh
  let fees := Cached.adjusted mode ids (Cached.lookup pay)
  let next := Stack.next c.live i fresh fees
  let slots := match mode with
    | none => []
    | some k => LSM.evolve k ids c.slots (cover (Stack.unpack next.stack))
  ⟨next,pay,slots⟩

def step (mode : Cached.Mode) (c : Cursor) (i : Nat) (fresh : IDs) (row : Nat → Nat) :=
  decideStep mode c i fresh (materialize c i fresh row)

def display (mode : Cached.Mode) (c : Cursor) :=
  match mode with
  | none => cover (Stack.unpack c.live.stack)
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
    width c i fresh = Cached.width (erase c) i fresh := rfl

theorem materialize_eq (c : Cursor) (i : Nat) (fresh : IDs) (row : Nat → Nat) :
    materialize c i fresh row = Cached.materialize (erase c) i fresh row := rfl

theorem display_eq (mode : Cached.Mode) (c : Cursor) :
    display mode c = Cached.display mode (erase c) := by cases mode <;> rfl

theorem decideStep_eq {c : Cursor} {i : Nat}
    (ok : Stack.Good i c.live) (mode : Cached.Mode) (fresh : IDs) (pay : Cached.Cache) :
    erase (decideStep mode c i fresh pay) = Cached.decideStep mode (erase c) i fresh pay ∧
      Stack.Good (i+1) (decideStep mode c i fresh pay).live := by
  let ids := c.live.seen ++ fresh
  let fees := Cached.adjusted mode ids (Cached.lookup pay)
  obtain ⟨move,valid⟩ := Stack.next_eq ok fresh fees
  refine ⟨?_,valid⟩
  let make := fun l : Raw.Fractional.Live =>
    Cached.Cursor.mk l pay (Cached.liftSlots mode ids c.slots l.pools)
  have eq := congrArg make move
  cases mode <;> exact eq

theorem step_eq {c : Cursor} {i : Nat}
    (ok : Stack.Good i c.live) (mode : Cached.Mode) (fresh : IDs) (row : Nat → Nat) :
    erase (step mode c i fresh row) = Cached.step mode (erase c) i fresh row ∧
      Stack.Good (i+1) (step mode c i fresh row).live :=
  decideStep_eq ok mode fresh _

theorem scan_eq {c : Cursor} {i : Nat} (ok : Stack.Good i c.live)
    (mode : Cached.Mode) (obs : Answers) (xs : List IDs) :
    scan mode obs c i xs = Cached.runTable mode obs (erase c) i xs := by
  induction xs generalizing i c with
  | nil => rfl
  | cons fresh xs ih =>
    obtain ⟨eq,good⟩ := step_eq ok mode fresh (obs i)
    rw [scan,Cached.runTable,ih good,display_eq,eq]

theorem raw_eq (xs : List IDs) (obs : Answers) : raw xs obs = plan xs obs :=
  (scan_eq (c:=begin) Stack.start_good none obs xs).trans (Cached.raw_eq xs obs)

theorem projected_eq (k : LSM.Schema) (xs : List IDs) (obs : Answers) :
    projected k xs obs = physical k xs obs :=
  (scan_eq (c:=begin) Stack.start_good (some k) obs xs).trans (Cached.projected_eq k xs obs)

#print axioms decideStep_eq
#print axioms raw_eq
#print axioms projected_eq
end Ticket.Dyadic.Stacked

