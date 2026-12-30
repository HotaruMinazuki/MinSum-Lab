import TSCDriver

namespace Ticket.Threshold.Runs
open Machine Machine.Raw
open Machine.Raw.Fractional (Fee)

/-- Two consecutive extensions with a single charged merge after them. -/
def cascade : List IDs := [[0],[1],[2],[3],[4],[5]]
def price (x : Nat) : Fee :=
  match x with
  | 0 => ⟨2,1,by decide⟩
  | 1 => ⟨26,5,by decide⟩
  | 2 => ⟨21,20,by decide⟩
  | 3 => ⟨21,10,by decide⟩
  | 4 => ⟨101,100,by decide⟩
  | _ => ⟨9,10,by decide⟩

def enormous (x : Nat) : Fee :=
  if x%3=0 then ⟨0,1,by decide⟩
  else ⟨2*10^120+x,10^120,by decide⟩

example : Three cascade (Cursor.units price (Cursor.denominator cascade price))
    (Cursor.denominator cascade price) (stream cascade price) :=
  stream_three _ _ (by unfold valid cascade; decide)

#eval stream cascade price
#eval stream cascade price == online cascade (Cursor.units price 100) 100
#eval stream demo enormous
#eval stream demo (fun _ => ⟨0,1,by decide⟩)

end Ticket.Threshold.Runs
