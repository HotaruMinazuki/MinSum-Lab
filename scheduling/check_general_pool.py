"""Exact source-by-source audit of the General pool screen and zero cover."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
import json
from random import Random
import sys
sys.dont_write_bytecode = True
from general_pool import run_tables, GeneralPool
from bounds.schedules import convert, occurrences
from sim.general_audit import adversarial_table, backup_sources, burst, replace_extra
from sim.model import union
from sim.setopt import evaluate, rectangle_dp, set_dp


def pay(a,source,stats):
    actual = evaluate(a.rows,source)
    path = convert(a.batches,[frozenset(row) for row in source]).history
    comp = evaluate(a.crows,path)
    assert comp.build <= 2*actual.build and comp.read <= actual.read
    buys = [new-old for new,old in zip(path,[frozenset()]+path)]
    spans = {}
    for start,end,mask in occurrences(path):
        for step in range(start,end+1):
            spans[step,mask] = (start,end)
    reserved = defaultdict(list)
    for t,u,v,z in a.free_intervals:
        s, = [mask for mask in path[t] if mask&z]
        reserved[spans[t,s][0],s].append((u,v))
    groups = defaultdict(list)
    rent = Q(0)
    for x in a.atoms:
        if x.canceled or x.retire is None:
            continue
        offer = next(((t,s) for t in range(x.issue+1,x.retire+1)
                      for s in buys[t] if s&x.oldest),None)
        if offer is None:
            s, = [mask for mask in path[x.issue] if mask&x.oldest]
            l,r = spans[x.issue,s]
            assert l <= x.issue <= x.retire <= r
            assert l <= x.start < x.end <= r+1
            reserved[l,s].append((x.start,x.end))
            rent += x.mass
            stats['rent_groups'] += 1
        else:
            t,s = offer
            assert not x.mask&~s
            groups[t,s,a.snapshots[t][x.uid]].append(x)
            stats['purchase_atoms'] += 1
    for slots in reserved.values():
        slots.sort()
        assert all(end<=start for (_,end),(start,_) in zip(slots,slots[1:]))
    assert a.alpha*rent+a.good <= comp.read
    bills = Counter()
    for (t,s,uid),atoms in groups.items():
        event, = {x.event for x in atoms}
        step, = {x.retire for x in atoms}
        assert event is not None and t <= step
        mask = union(x.mask for x in atoms)
        assert a.crows[step][mask] <= a.crows[t][mask]
        bills[t,s] += a.crows[t][mask]
        stats['multiple_atoms_one_purchase'] += len(atoms)>1
    for t,batch in enumerate(a.batches):
        assert len(buys[t]) == bool(batch)
        if batch:
            s, = buys[t]
            assert a.birth_weight*a.crows[t][batch]+bills[t,s] <= a.kappa*a.crows[t][s]
    H = a.W+a.C
    assert H <= a.B0+a.P+rent+sum(bills.values())
    assert H+(a.birth_weight-1)*a.B0 <= a.P+a.kappa*comp.build+(comp.read-a.good)/a.alpha
    assert a.kappa*a.P <= a.W+a.birth_weight*a.C
    assert a.trace().cost <= a.factor*(actual.cost-a.good)+a.good
    stats['comparators'] += 1
    return actual


def additive(prefix):
    return [[sum(x for j,x in enumerate(prefix[:i]) if m>>j&1)
             for m in range(1<<i)] for i in range(1,len(prefix)+1)]


def trials(rng):
    yield [[0],[0],[0,0],[0,0],[0,0,10,10]],True
    yield additive([56,48,40])+[[0]+[30]*15],False
    yield additive([14,56])+[[0]+[4]*7]*3,True
    yield burst(False),False
    yield burst(True),False
    yield replace_extra(6),False
    for i in range(42):
        yield adversarial_table(rng,3,4+i%2,i%5),True
    for i in range(96):
        yield adversarial_table(rng,4+i%3,7+i%6,i%5),False


def check():
    rng = Random(222)
    stats = Counter()
    peak = Q(0)
    for rows,exact in trials(rng):
        a = run_tables(rows,check=len(rows[-1])<=64)
        assert evaluate(rows,a.path).cost == a.trace().cost
        stats.update(a.stats)
        stats['runs'] += 1
        stats['nonmonotone_cases'] += any(x<y for c,w in zip(a.crows,a.rows)
                                            for x,y in zip(c,w))
        for src in backup_sources(a,rng):
            pay(a,src,stats)
        if exact:
            opt1,opt2 = set_dp(rows),rectangle_dp(rows)
            assert opt1.cost == opt2.cost
            pay(a,opt1.covers,stats)
            pay(a,opt2.covers,stats)
            if opt1.cost:
                peak = max(peak,a.trace().cost/opt1.cost)
            stats['dual_exact'] += 1
    k,h,alpha = GeneralPool.kappa,GeneralPool.h,GeneralPool.alpha
    assert 2*k*alpha == 1
    assert (2+alpha/h+h+3*alpha+(2+h)/k)*2*k*k/(k-1) == GeneralPool.factor
    assert all(stats[x] for x in ['bad_intervals','good_intervals','replaced_packet',
                                  'packet_only_release','two_mature','canceled_births'])
    return dict(seed=222,bound=str(GeneralPool.factor),peak_exact=str(peak),events=stats)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    print(json.dumps(check(),indent=2))
