import Work
import AcceleratedDemo

namespace Ticket.Machine.Raw.Fractional.Demo
open Jump

def volumeExample : List IDs := [[1],[2],[3],[4],[],[5],[6],[],[7],[],[],[],[]]

def volumePrices : Tape := fun _ x =>
  ⟨[0,1,7,1,9,2,1,11][x]?.getD 0,1,by decide⟩

def diagnostics (xs : List IDs) (p : Tape) :=
  let r := timed xs p
  let v := volume xs p
  (xs.length,total ticket xs,r.rounds,v,rank r.final.pools)

#eval diagnostics volumeExample volumePrices
#eval diagnostics batches charges
#eval diagnostics batches tiny
#eval diagnostics [[9],[],[],[],[],[],[],[]] tiny

end Ticket.Machine.Raw.Fractional.Demo

