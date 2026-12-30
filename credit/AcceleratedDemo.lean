import Accelerated
import FractionalDemo

namespace Ticket.Machine.Raw.Fractional.Demo

def tiny : Tape := fun _ x =>
  if x = 11 then ⟨0,1,by decide⟩ else ⟨1,1000000000000000000000000,by decide⟩

theorem tiny_decreasing : Decreasing batches tiny := by
  intro x i j _ _ _
  exact Nat.le_refl _

theorem tiny_guarantee :
    Competitive batches (dynamic batches (numerator tiny (resolution batches tiny))
      (fall_units tiny_decreasing (resolution_ok batches tiny))) (resolution batches tiny)
        (accelerated batches tiny) :=
  accelerated_five distinct tiny_decreasing

def jumpCount (d : Nat) (pos : 0 < d) :=
  (Jump.choose (fun _ => 1) 1 d pos
    [Jump.single [9] 1 1]).ticks

#eval accelerated batches charges
#eval jumpCount 1000000000000000000000000 (by decide)
#eval resolution batches tiny
#eval accelerated batches tiny
#print axioms tiny_guarantee
end Ticket.Machine.Raw.Fractional.Demo

