import Rational
import EndpointDemo
namespace Ticket.Machine

namespace Raw.Demo

theorem scale_two :
    online ((dynamic a left fallL).scaled 2) (get a) 6 (by decide) = runA :=
  online_scale (q:=3) (k:=2) (by decide) (by decide)
    (dynamic_batches (fall:=fallL) (by unfold valid; decide))

theorem different_grids :
    (online ((dynamic a left fallL).scaled 2) (get a) 6 (by decide)).take 4 =
    (online ((dynamic b right fallR).scaled 3) (get b) 9 (by decide)).take 4 := by
  rw [scale_two,online_scale (q:=3) (k:=3) (by decide) (by decide)
    (dynamic_batches (fall:=fallR) (by unfold valid; decide))]
  exact first_four

#eval online ((dynamic a left fallL).scaled 2) (get a) 6 (by decide)
#eval online ((dynamic b right fallR).scaled 3) (get b) 9 (by decide)
end Raw.Demo
#print axioms Raw.Demo.different_grids
end Ticket.Machine

