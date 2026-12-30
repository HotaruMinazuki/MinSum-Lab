import HeapPrecision
import HeapMeter
import PrecisionDemo
import WorkDemo

namespace Ticket.Machine.Leftist.Demo
open Raw.Fractional

def report (xs : List IDs) (p : Tape) :=
  let r := timed xs p
  (xs.length,total ticket xs,r.rounds,Cost.melds xs p,online xs p == accelerated xs p)

#eval report Raw.Fractional.Demo.volumeExample Raw.Fractional.Demo.volumePrices
#eval report Raw.Fractional.Demo.batches Raw.Fractional.Demo.tiny
#eval report [[9],[],[],[],[],[],[],[]] Raw.Fractional.Demo.tiny
end Ticket.Machine.Leftist.Demo

namespace Ticket.Dyadic.Heaped.Demo
open Cached.Demo

#eval raw arrivals obs == Dyadic.plan arrivals obs
#eval projected schema arrivals obs == Dyadic.physical schema arrivals obs

theorem exact : raw arrivals obs = Dyadic.plan arrivals obs :=
  raw_eq (by unfold Machine.Raw.valid; decide) obs

theorem visible : projected schema arrivals obs = Dyadic.physical schema arrivals obs :=
  projected_eq (by unfold Machine.Raw.valid; decide) schema obs

#print axioms exact
#print axioms visible
end Ticket.Dyadic.Heaped.Demo

