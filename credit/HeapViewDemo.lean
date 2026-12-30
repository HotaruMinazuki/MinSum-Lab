import HeapViewCausal
import PrecisionDemo

namespace Ticket.Dyadic.Quick.Demo
open Machine Machine.Leftist.View

def batches : List IDs := [[0],[1],[2],[3],[4]]
def prices : List Nat := [102,116,116,114,122]
def row (i x : Nat) := den batches i * (prices[x]?.getD 0) - 1

#eval (raw batches row).getLast?
#eval (plan batches row).getLast?
#eval (projected ⟨id,id⟩ batches row).getLast?
#eval (physical ⟨id,id⟩ batches row).getLast?

theorem raw_ok : Reorder (raw batches row) (plan batches row) :=
  raw_perm (by unfold Machine.Raw.valid batches; decide) row

theorem projected_ok :
    Reorder (projected ⟨id,id⟩ batches row) (physical ⟨id,id⟩ batches row) :=
  projected_perm (by unfold Machine.Raw.valid batches; decide) _ row

open Cached.Demo

#eval raw arrivals obs
#eval projected schema arrivals obs

#print axioms raw_ok
#print axioms projected_ok
end Ticket.Dyadic.Quick.Demo

