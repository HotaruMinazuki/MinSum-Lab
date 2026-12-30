import StackPrecision
import PrecisionDemo
import WorkDemo

namespace Ticket.Machine.Stack.Demo
open Raw.Fractional

#eval Stack.online Demo.volumeExample Demo.volumePrices
#eval Stack.online Demo.batches Demo.tiny == accelerated Demo.batches Demo.tiny

end Ticket.Machine.Stack.Demo

namespace Ticket.Dyadic.Stacked.Demo
open Cached.Demo

#eval raw arrivals obs
#eval projected schema arrivals obs
#eval raw arrivals obs == Dyadic.plan arrivals obs
#eval projected schema arrivals obs == Dyadic.physical schema arrivals obs

end Ticket.Dyadic.Stacked.Demo

