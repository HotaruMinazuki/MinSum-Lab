import PrecisionTable

namespace Ticket.Dyadic.Cached.Demo
open Machine Machine.Raw

def arrivals : List IDs := [[], [0], [], [1], [], [2], [], [], [3,4]]
def schema : LSM.Schema := ⟨fun x => x % 2,id⟩

/-- Version zero drops from 5/2 to zero. The small upward perturbation
during a later step is eliminated by clipping against the cached bound. -/
def bid (i d x : Nat) :=
  if x = 0 then
    if i < 4 then if i = 1 then 5*d/2-1 else 5*d/2+1 else 0
  else if x = 1 then d/3
  else if x = 2 then d*6
  else 0

def obs (i x : Nat) := bid i (den arrivals i) x

def journal (mode : Mode) (c : Cursor) (i : Nat) : List IDs →
    List (Nat × Nat × List Nat × Path.Frame)
  | [] => []
  | fresh::rest =>
    let d := width c i fresh
    let a := materialize c i fresh (bid i d)
    let next := decideStep mode c i fresh a
    let nums := next.controller.seen.map (fun x => (lookup a x).num)
    (d,a.prices.size,nums,display mode next) :: journal mode next (i+1) rest

theorem virtual_exact : raw arrivals obs = plan arrivals obs := raw_eq _ _
theorem lsm_exact : projected schema arrivals obs = physical schema arrivals obs :=
  projected_eq _ _ _

#eval journal none begin 0 arrivals
#eval journal (some schema) begin 0 arrivals
#eval raw arrivals obs == plan arrivals obs
#eval projected schema arrivals obs == physical schema arrivals obs
#print axioms virtual_exact
#print axioms lsm_exact
end Ticket.Dyadic.Cached.Demo

