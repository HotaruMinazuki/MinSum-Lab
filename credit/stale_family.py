"""A dimension-independent counterexample to per-version stale reuse bounds.

Each input batch here has one item. Timestamps are zero-based. All keys are
distinct except for records at 0 and 3. The price of one physical merge uses
only the latest record of each of its keys. Until the two relevant records
join, their weights remain different physical costs.
"""
from __future__ import annotations

from argparse import ArgumentParser
from pathlib import Path
import sys
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from sim.deadline import Deadline


def family(k):
    assert k >= 0
    rows = [(0,9), (3,4), (6,9), (7,8), (8,4), (10,25), (23,12)]
    states = [(24,33,38,11)]
    for _ in range(k):
        s,a,b,v = states[-1]
        assert 2 <= v < a-1 and a <= b <= 2*a-4
        rows.extend([(s+1, b+1), (s+a-2, b-a+4)])
        states.append((s+a-1, b+4, 2*b+1, b-a+3))
    return rows, states


def audit(k):
    data, states = family(k)
    state = dict((s,(a,b,v)) for s,a,b,v in states)
    masses=[]
    d=Deadline(skip=False)
    stale=[]
    actual_writes=0
    def internal(mask):
        w = 0
        while mask:
            bit=mask & -mask
            i=bit.bit_length()-1
            if i or not mask & 2:
                w += masses[i]
            mask ^= bit
        return w
    def event(t, bit):
        nonlocal actual_writes
        start = set(d.files)
        activated=[]
        def record(mask):
            activated.append(mask)
            return internal(mask)
        d._event(t, bit, record)
        assert len(activated) == 1
        now = set(d.files)
        new = now - start
        actual_writes += sum(internal(m) for m in new)
        assert not any((m & 3) == 3 for m in now)
        if t > 3 and activated[0] & 1:
            assert any(m & 1 for m in new)
            stale.append(t)
        if t in state:
            a,b,v=state[t]
            assert len(d.pools)==1 and len(now)==2
            p=d.pools[0]
            assert p.end == t+a-1 and p.trigger()==t+v
            assert p.base_mass==a and p.extra_mass==0
            assert p.base & 1 and internal(p.base)==a
            assert p.outer.f.mask & 2 and p.outer.f.nominal==b
            assert internal(p.outer.f.mask)==b
    for t,w in data:
        while d.pools and d.pools[-1].due < t:
            event(d.pools[-1].due,0)
        bit=1<<len(masses)
        masses.append(w)
        event(t,bit)
    while d.pools[-1].due <= states[-1][0]:
        event(d.pools[-1].due,0)
    assert stale == [9, *(s for s,*_ in states)]
    return {'extensions': k, 'batches': len(data), 'stale_rewrites': len(stale),
            'last': stale[-1], 'initial_writes': sum(masses),
            'actual_writes': actual_writes}


if __name__=='__main__':
    p=ArgumentParser()
    p.add_argument('--rounds',type=int,default=64)
    args=p.parse_args()
    for k in sorted({0,1,2,8,args.rounds}):
        print(audit(k))
    print('PASSED')
