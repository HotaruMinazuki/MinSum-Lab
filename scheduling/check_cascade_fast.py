"""Event-for-event differential check of complete current states."""
from collections import Counter
import json
from cascade import Cascade
from cascade_fast import FastCascade
from check_cascade import trace,witness
from check_precursor_fast import inputs


def states(x):
    return sorted((p.owner.end,FastCascade.state(p)) for p in x.pools)


def cases():
    yield from inputs()
    yield list(witness(True))
    for t in (None,72,74):
        yield list(trace(t,dynamic=True,marked=49))
    yield list(trace(dynamic=True,loss=72,marked=49))


def test():
    agg = Counter()
    for rows in cases():
        a,b = FastCascade(),Cascade(dynamic=True)
        for row in rows:
            assert a.next_row(row)==b.next_row(row)
            assert states(a)==states(b)
        assert a.stats['events']+a.stats['jumped_events']==(
            b.stats['activations']+b.stats['batched_events'])
        assert a.stats['structural']<=2*a.batch_count
        agg.update(a.stats)
        agg['runs'] += 1
    assert agg['marked'] and agg['pair_jumps'] and agg['solo_jumps']
    stress = FastCascade()
    for _ in range(60):
        stress.next((0,))
    assert stress.stats['jumped_events']>10**17
    assert stress.stats['events']<800
    return dict(seed=1003,differential=agg,sixty_zeros=stress.stats)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('assertions must be enabled')
    print(json.dumps(test(),indent=2))
