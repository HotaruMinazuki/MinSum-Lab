"""Exact regression, including simultaneous and interrupted reservations."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
import json
from escrow import Escrow, run, File
from check_precursor import cases, cover_dp, opt_cost, score
from check_precursor_dynamic import cases as rows, as_batches


def trace(interrupt=None,dynamic=False,loss=None,marked=47):
    stream = {0:75,8:64,15:59,73-marked:marked,71:100}
    if interrupt is not None:
        stream[interrupt] = 200
    past = []
    for i in range(79):
        batch = (stream[i],) if i in stream else ()
        past.extend(batch)
        if i==loss:
            past[1] = 0
        yield tuple(past) if dynamic else batch


def local():
    # Arbitrary local frontiers.  The incoming marked file, when present,
    # satisfies only the two quantitative hypotheses used in the proof.
    count = Counter()
    for debt in (0,4,9,11,12):
        A = Escrow()
        z = int(A.c*100+A.a*debt)+1 if debt else 0
        for first,b,delay in product(range(0,101,4),range(5,131,5),(0,2,10,40)):
            if first and first<=z:
                continue
            chosen = (first or z)-z
            weights = (100,z,chosen,b)
            a = Escrow()
            a.weights = list(map(Q,weights))
            rem = [File(1<<i,Q(w),Q(delay if i==3 else 0))
                   for i,w in enumerate(weights) if i and w]
            a.arrange(File(1,Q(100),Q(100)),rem,Q(debt),rem[0] if debt else None)
            count[a.pools[0].label] += 1
    assert count['pass'] and count['triple']
    return count


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('assertions must be enabled')
    stats = Counter()
    peak = Q(0)
    special = {}
    for dynamic in (False,True):
        rng = rows() if dynamic else cases()
        special_data = [('normal',list(trace(dynamic=dynamic))),
                        ('interrupt_pass',list(trace(72,dynamic))),
                        ('interrupt_triple',list(trace(74,dynamic)))]
        if dynamic:
            special_data.append(('erase',list(trace(dynamic=True,loss=72))))
        for tag,data in [*special_data,*[(None,d) for d in rng]]:
            a,path = run(data,dynamic)
            stats.update(a.stats)
            stats['dynamic' if dynamic else 'fixed'] += 1
            batches = as_batches(data,False) if dynamic else data
            assert score(batches,path).cost == a.cost
            if tag:
                special[('dynamic_' if dynamic else 'fixed_')+tag] = a.traces
                if tag=='normal':
                    assert a.stats['triple_triggered'] == 1
                elif tag.startswith('interrupt'):
                    assert a.stats[tag.replace('interrupt','captured')] == 1
                else:
                    assert a.stats['pass_triggered'] and a.stats['lossy_activation']
            opt = None
            if not dynamic and not tag:
                opt = opt_cost(batches,fast=False)
            if len(a.actual)<=3:
                ref = cover_dp(batches).cost
                assert opt is None or opt==ref
                opt = ref
                stats['unrestricted_dp'] += 1
            if opt is not None:
                assert a.B+a.S <= (1+a.epsilon)*opt
                assert a.cost <= Q(114,25)*opt
                if opt:
                    peak = max(peak,a.cost/opt)
    print(json.dumps(dict(positive=str(Escrow.ratio),
                          all_weights=str(Escrow.ratio*(1+Escrow.epsilon)),
                          displayed_bound="114/25",peak_test_only=str(peak),
                          counts=stats,local=local(),
                          trace_columns='s action D debt p b f carry aside_extension',
                          traces=special),indent=2))
