import Timed
import AcceleratedDemo

namespace Ticket.Machine.Raw.Fractional.Demo
open Jump

def report (xs : List IDs) (p : Tape) :=
  let r := timed xs p
  (r.output,r.rounds,rank r.final.pools,8*xs.length + 14*total ticket xs)

#eval report batches charges
#eval report batches tiny
#eval report [[9],[],[],[],[],[],[],[]] tiny
#eval report [[11],[],[],[],[],[],[],[]] tiny
#eval report [[9],[],[11],[],[],[]] (fun _ x =>
  if x = 9 then ⟨7,3,by decide⟩ else ⟨1,1000000000000000000000000,by decide⟩)

theorem timed_guarantee :
    Competitive batches (dynamic batches (numerator tiny (resolution batches tiny))
      (fall_units tiny_decreasing (resolution_ok batches tiny))) (resolution batches tiny)
        (timed batches tiny).output := timed_five distinct tiny_decreasing

#print axioms timed_guarantee
end Ticket.Machine.Raw.Fractional.Demo

