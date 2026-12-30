"""Rebuild the complete heap, event-count and precision chain from source."""
import argparse
import sys
sys.dont_write_bytecode = True
import check_live as core

def run(lean):
    core.CHAIN += """Versions Freeze LSMCost LSM Compact LSMStream
Saving Margin Fuse Compress RoundGrid Dyadic Clipped PrecisionCache
PrecisionFast PrecisionSupport PrecisionTable StackOrder StackCache StackStep
StackJump StackLive StackPrecision Meld Drain HeapKeys HeapPool HeapStack
HeapJump HeapScale HeapLive HeapPrecision HeapWork HeapMeter
HeapView HeapViewLSM HeapViewPrecision HeapViewCausal
HeapTrace HeapTracePool HeapTraceStack HeapTraceLive HeapTraceCount HeapTracePrecision HeapTraceScale HeapTraceGrid
PrecisionRunner HeapRunner""".split()
    core.EXAMPLES += ['PrecisionDemo','StackDemo','HeapDemo','HeapViewDemo','HeapTraceDemo']
    core.REQUIRED.update({
        'Ticket.Machine.Stack.five','Ticket.Machine.Stack.pop_count',
        'Ticket.Machine.Leftist.comparisons','Ticket.Machine.Leftist.drain_ranked',
        'Ticket.Machine.Leftist.update_eq','Ticket.Machine.Leftist.block_eq',
        'Ticket.Machine.Leftist.next_eq','Ticket.Machine.Leftist.five',
        'Ticket.Machine.Leftist.Cost.meld_bound',
        'Ticket.Machine.Leftist.Cost.linear_melds',
        'Ticket.Dyadic.Heaped.raw_eq','Ticket.Dyadic.Heaped.projected_eq',
        'Ticket.Dyadic.Heaped.raw_causal','Ticket.Dyadic.Heaped.projected_causal',
        'Ticket.Dyadic.Cached.ready_table','Ticket.Dyadic.Cached.raw_eq',
        'Ticket.Dyadic.Cached.projected_eq',
        'Ticket.Machine.Leftist.View.expose_visits','Ticket.Machine.Leftist.View.five',
        'Ticket.Machine.Leftist.View.Reorder.project',
        'Ticket.Dyadic.Quick.raw_perm','Ticket.Dyadic.Quick.projected_perm',
        'Ticket.Dyadic.Quick.raw_five','Ticket.Dyadic.Quick.projected_five',
        'Ticket.Dyadic.Quick.causal',
        'Ticket.Machine.Leftist.Trace.nonempty','Ticket.Machine.Leftist.Trace.comparisons',
        'Ticket.Machine.Leftist.Trace.length','Ticket.Machine.Leftist.Trace.all_calls',
        'Ticket.Machine.Leftist.Trace.scale_bound','Ticket.Dyadic.Trace.same',
        'Ticket.Dyadic.Trace.controller',
    })
    core.build(lean,core.HERE/'heap_build.json')

if __name__ == '__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--lean',default='lean')
    run(parser.parse_args().lean)

