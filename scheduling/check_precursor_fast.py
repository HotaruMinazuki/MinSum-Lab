"""Cross-check the skip rule against the auditable per-event scheduler."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
import json
import random
import sys
sys.dont_write_bytecode = True
from check_precursor_dynamic import cases
from precursor import Precursor
from precursor_fast import FastPrecursor, phase


def states(a):
    return tuple(sorted((p.owner.end,phase(p)) for p in a.pools))


def inputs():
    yield from cases()
    for weights in product((Q(1,16),Q(1,8),Q(3,16),Q(5,16)),repeat=2):
        yield [weights[:1]]+[weights]*4
    rng = random.Random(1003)
    for i in range(70):
        row = []
        test = []
        for j in range(6+i%5):
            row = [max(Q(1,32),x/2) if rng.random()<.17 else x for x in row]
            if rng.random() < .7:
                row.append(rng.choice((Q(1,32),Q(1,8),Q(1,4),Q(1,2),1,4,7)))
            test.append(tuple(row))
        yield test


def check():
    total = Counter()
    for rows in inputs():
        a = FastPrecursor()
        b = Precursor(dynamic=True)
        for row in rows:
            assert a.next_row(row) == b.next_row(row)
            assert states(a) == states(b)
        assert a.stats['events']+a.stats['jumped_events'] == (
            b.stats['activations']+b.stats['batched_events'])
        assert a.stats['structural'] <= 2*a.batch_count
        total.update(a.stats)
        total['runs'] += 1
    assert total['pair_jumps'] and total['solo_jumps']
    adversarial = FastPrecursor()
    for _ in range(60):
        adversarial.next((0,))
    assert adversarial.stats['jumped_events'] > 10**18
    assert adversarial.stats['events'] < 400
    return dict(seed=1003,differential=total,tiny_weight_example=adversarial.stats)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    print(json.dumps(check(),indent=2))
