"""Enumerate every shared-coin branch, with exact conditional probabilities."""
from collections import Counter
from fractions import Fraction as Q
from random import Random
import json
from bernoulli import Bernoulli
from check_fractional import cases, Branch
from check_paired import as_batches, score, cover_dp, opt_cost


class Exact(Bernoulli):
    def __init__(self,choices):
        super().__init__()
        self.choices = iter(choices)

    def choose(self,p):
        x = next(self.choices,None)
        if x is None:
            raise Branch(p)
        return x


def one(data,dynamic,stats):
    work = [(Q(1),())]
    batches = as_batches(data,False) if dynamic else data
    spend = Counter()
    reads = Counter()
    writes = Counter()
    occupancy = Counter()
    file_mass = Counter()
    limit = {}
    mass = {}
    metrics = {}
    probability = Q(0)
    while work:
        factor,choices = work.pop()
        a = Exact(choices)
        step = a.next_row if dynamic else a.next
        masks = frozenset()
        path = []
        trace = []
        try:
            for t,row in enumerate(data):
                out = step(row)
                path.append(out)
                # An earlier component always moves as a whole.
                for m in masks:
                    assert sum(m&n==m for n in out)==1
                masks = out
                files = {}
                for f in a.files():
                    key = (t,f.tag)
                    want = a.price(a.flatten(f.slices))
                    upper = f.slices[0][1] if f.principal else Q(1)
                    assert mass.setdefault(key,want)==want
                    assert limit.setdefault(key,upper)==upper
                    files[key] = (a.actual(f.mask),int(bool(f.mask)))
                ledger = (a.max_reads,a.B0+a.pack_writes,a.expected_bound,
                          a.H,a.N,a.E,a.S,a.B0,a.good,a.early,a.virtual_packing,
                          a.no_pack,a.zero_wait,a.direct_wait,a.direct_mass)
                assert metrics.setdefault(t,ledger)==ledger
                trace.append((t,a.cost,a.integral,a.materialized,files))
        except Branch as ex:
            p, = ex.args
            assert 0<p<1
            work.extend(((factor*p,choices+(True,)),(factor*(1-p),choices+(False,))))
            continue
        probability += factor
        assert score(batches,path).cost==a.cost
        for t,total,area,actual,files in trace:
            spend[t] += factor*total
            reads[t] += factor*area
            writes[t] += factor*actual
            for key,(value,present) in files.items():
                file_mass[key] += factor*value
                occupancy[key] += factor*present
        stats['leaves'] += 1
    assert probability==1
    for key,value in mass.items():
        assert file_mass[key]==value
        assert occupancy[key]<=limit[key]
        stats['files_checked'] += 1
    for t,(r,w,total,*_) in metrics.items():
        assert reads[t]<=r and writes[t]==w and spend[t]<=total
    opt = None
    cost = spend[len(data)-1]
    if not dynamic:
        opt = opt_cost(batches,fast=False)
    if len(a.weights)<=3:
        unrestricted = cover_dp(batches).cost
        assert opt is None or opt==unrestricted
        opt = unrestricted
        stats['general_dp'] += 1
    if opt is not None:
        assert a.B0+a.S+a.good<=opt and cost<=4*opt
        stats['offline'] += 1
    stats['dynamic' if dynamic else 'fixed'] += 1
    for key,value in dict(bridge=a.bridge,free_after=a.good,busy=a.busy,
                          owner_credit=a.early,write_discount=a.virtual_packing-a.pack_writes,
                          service_deficit=a.B0+a.N-a.H-a.E,
                          service_surplus=a.E).items():
        if value:
            stats['with_'+key] += 1
    stats.update(a.stats)
    return cost/opt if opt else Q(0)


def falling():
    yield [(12,),(12,5),(9,0),(4,0,4),(3,0,2),(0,0,0)]
    yield [(8,),(8,10),(0,10),(0,10),(0,10),(0,10),(0,10),(0,10),(0,8)]
    yield [(4,),(4,8),(0,8),(0,8),(0,8),(0,8),(0,8),(0,8),(0,8)]
    yield [(9,),(8,),(7,),(6,2),(3,0),(2,0),(1,0),(1,0),(0,0)]
    rng = Random(877)
    for r in range(95):
        rows,row = [],[]
        for t in range(6+r%5):
            for j,v in enumerate(row):
                if v>0 and rng.random()<.27:
                    row[j] = rng.choice((0,v/2,max(v-1,Q(0))))
            if rng.random()<.82 and (r>=40 or len(row)<3):
                row.append(Q(rng.choice((0,1,2,3,4,5,8,13))))
            rows.append(tuple(row))
        yield rows


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('assertions must be enabled')
    counts = Counter()
    peak = max(one(rows,False,counts) for rows in cases())
    peak = max(peak,max(one(rows,True,counts) for rows in falling()))
    assert all(counts[key] for key in ('splits','zero_reset','with_bridge','with_busy',
                       'with_free_after','with_owner_credit','with_write_discount',
                       'with_service_deficit','with_service_surplus'))
    print(json.dumps(dict(seeds=[228,877],ratio=4,test_peak=str(peak),
                          counts=counts),indent=2))
