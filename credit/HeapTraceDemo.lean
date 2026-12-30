import HeapTraceGrid
import HeapViewDemo
import HeapDemo

namespace Ticket.Machine.Leftist.Trace.Demo
open Raw.Fractional

def report (xs : List IDs) (p : Tape) :=
  let z := ledger xs p
  let s := history xs p
  (xs.length,total ticket xs,z.length,total paid z,total tests z,s.length,
    total copies s,total visits s,z.length == Cost.melds xs p)

#eval report Raw.Fractional.Demo.volumeExample Raw.Fractional.Demo.volumePrices
#eval report Raw.Fractional.Demo.batches Raw.Fractional.Demo.tiny
#eval report [[9],[],[],[],[],[],[],[]] Raw.Fractional.Demo.tiny
#eval report (List.replicate 10 []) Raw.Fractional.Demo.tiny

end Ticket.Machine.Leftist.Trace.Demo

namespace Ticket.Dyadic.Trace.Demo
open Machine Machine.Leftist.Trace

def report (mode : Mode) (xs : List IDs) (obs : Answers) :=
  let z := run Quick.step mode xs obs
  let g := grids Quick.step mode xs obs
  (xs.length,total ticket xs,z.length,total paid z,total tests z,g.length,
    total copies g,total visits g,bits xs xs.length)

#eval report none Quick.Demo.batches Quick.Demo.row
#eval report (some ⟨id,id⟩) Quick.Demo.batches Quick.Demo.row
#eval report none Cached.Demo.arrivals Cached.Demo.obs
#eval report (some Cached.Demo.schema) Cached.Demo.arrivals Cached.Demo.obs
end Ticket.Dyadic.Trace.Demo

