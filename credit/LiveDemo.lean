import Live
import FractionalDemo

namespace Ticket.Machine.Raw.Fractional.Demo

theorem live_guarantee :
    Competitive batches (dynamic batches (numerator charges (resolution batches charges))
      (fall_units monotone (resolution_ok batches charges))) (resolution batches charges)
        (onlineFees batches charges) :=
  onlineFees_five distinct monotone

theorem live_execution : onlineFees batches charges = replay batches charges := by
  rw [onlineFees_eq distinct monotone]
  exact stream_eq (resolution_pos _ _) distinct monotone (resolution_ok _ _)

def summary (c : Live) := (c.grid,cover c.pools)

def journal (p : Tape) (i : Nat) (c : Live) : List IDs → List (Nat × Path.Frame)
  | [] => []
  | fresh::xs =>
    let next := update c i fresh (p i)
    summary next :: journal p (i+1) next xs

#eval journal charges 0 empty batches
#eval onlineFees batches charges
#eval replay batches charges
#print axioms live_guarantee
#print axioms live_execution
end Ticket.Machine.Raw.Fractional.Demo

