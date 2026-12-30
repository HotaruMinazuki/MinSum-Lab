"""Local-only LSM pricing for whole-file deadline pools.

Controller.step sees the current per-version sizes and appends new keys.
Prices are read only for the union of committed input files. The optional
checker deliberately has stronger access, after each decision, and never
returns any information to Controller.
"""
from __future__ import annotations
from argparse import ArgumentParser
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as Q
from random import Random


def members(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


def union(xs):
    mask = 0
    for x in xs:
        assert mask & x == 0
        mask |= x
    return mask


def price(mask, values):
    return sum((values[i] for i in members(mask)), Q())


def winners(mask, keys):
    """Model a sorted multiway merge. Only keys in selected files occur."""
    newest = {}
    for i in members(mask):
        newest[keys[i]] = 1 << i
    return sum(newest.values())


@dataclass(frozen=True, slots=True)
class File:
    ids: int
    nominal: Q
    end: Q


@dataclass(frozen=True, slots=True)
class Pool:
    base: int
    g: Q
    head: int
    p: Q
    end: Q
    other: tuple[File, ...]

    @property
    def main(self):
        return File(self.base | self.head, self.g + self.p, self.end)

    @property
    def due(self):
        return self.other[0].end if self.other else self.end


@dataclass(frozen=True, slots=True)
class Issue:
    seq: int
    when: Q
    start: Q
    end: Q
    released_mass: Q
    w: Q
    support: int
    released: int
    committed: int
    output: int


class Controller:
    def __init__(self, audit=None):
        self.audit = audit
        self.groups = []
        self.archive = 0
        self.keys = []
        self.now = 0
        self.seq = 0
        self.values = ()

    def cover(self):
        ans = {f.ids for p in self.groups for f in (p.main, *p.other)}
        if self.archive:
            ans.add(self.archive)
        return frozenset(ans)

    def event(self, s, batch):
        previous = self.cover() if self.audit else None
        release = batch
        collateral = 0
        held, retired, start = Q(), Q(), s
        old, candidates = [], []
        for p in self.groups:
            if p.due > s:
                old.append(p)
                continue
            release |= p.head
            retired += p.p
            for f in p.other:
                if f.end <= s:
                    release |= f.ids
                    retired += f.nominal
                else:
                    candidates.append(f)
            if p.end <= s:
                release |= p.base
                retired += p.g
            else:
                start = max(start, p.end)
                collateral |= p.base
                held += p.g
        assert release and held <= retired
        mandatory = release | collateral | self.archive
        # These inputs are irrevocably committed to one output even if w=0.
        support = winners(mandatory, self.keys) & release
        support = sum(1 << i for i in members(support) if self.values[i])
        w = price(support, self.values)
        g, e = held + w, start + w
        if not g:
            assert not candidates
            self.archive = mandatory
            self.groups = old
            out = mandatory
        else:
            self.archive = 0
            keep = []
            for p in old:
                if p.end <= e:
                    candidates.extend((p.main, *p.other))
                else:
                    keep.append(p)
            candidates.sort(key=lambda f: (f.end, f.ids & -f.ids))
            i, total, head = 0, Q(), 0
            while i < len(candidates) and total + candidates[i].nominal < g:
                total += candidates[i].nominal
                head |= candidates[i].ids
                i += 1
            self.groups = keep + [Pool(mandatory, g, head, total, e, tuple(candidates[i:]))]
            out = mandatory | head
        self.seq += 1
        if self.audit:
            self.audit.event(self, previous, batch, Issue(
                self.seq, s, start, e, retired, w, support, release, mandatory, out))

    def step(self, new_keys, current_prices):
        """Versions append in increasing timestamp order. Expiry may lower size."""
        n = len(self.keys)
        self.keys.extend(new_keys)
        values = tuple(map(Q, current_prices))
        assert len(values) == len(self.keys) and all(v >= 0 for v in values)
        assert all(x >= y for x, y in zip(self.values, values))
        self.values = values
        fresh = (1 << len(self.keys)) - (1 << n)
        s = self.now
        if self.audit:
            self.audit.arrival(self, fresh)
        if fresh or any(p.due == s for p in self.groups):
            self.event(s, fresh)
        while self.groups:
            s = min(p.due for p in self.groups)
            if s >= self.now + 1:
                break
            self.event(s, 0)
        self.now += 1
        if self.audit:
            self.audit.step(self)
        return self.cover()


class Evidence:
    """Post-decision measurements. No query in this class influences a merge."""
    def __init__(self):
        self.stats = Counter()
        self.base_prices = []
        self.birth = []
        self.cuts = []
        self.next_version = {}
        self.history = []
        self.positive = []
        self.live = []
        self.local_rows = []
        self.local_columns = []
        self.archive = []
        self.rows = []
        self.y = []
        self.prev = frozenset()
        self.nominal = self.retired = self.actual = self.zero_paid = Q()
        self.stale = Counter()
        self.final_stale = {}
        self.nu_time = self.nu_integral = Q()
        self.nu_peak = 0
        self.pending = {}
        self.spent = {}

    @staticmethod
    def block(cover, item):
        return next(f for f in cover if f >> item & 1)

    def arrival(self, c, fresh):
        current = winners((1 << len(c.keys))-1,c.keys)
        self.row = tuple(v if current>>x & 1 else Q() for x,v in enumerate(c.values))
        for x in members(fresh):
            older = next((i for i in range(x-1,-1,-1) if c.keys[i]==c.keys[x]),None)
            if older is not None:
                self.next_version[older] = x
            self.birth.append(c.now)
            self.cuts.append(c.seq+1)
            self.base_prices.append(self.row[x])
        self.rows.append(self.row)
        initial = c.cover() | ({fresh} if fresh else set())
        visible = union(winners(f,c.keys) for f in initial)
        self.local_rows.append(tuple(
            v if visible>>x & 1 else Q() for x,v in enumerate(c.values)))
        self.local_y = [Q()]*len(c.values)

    def charge_overlap(self,t,cover,c):
        if t == self.nu_time:
            return
        assert t > self.nu_time
        visible = union(winners(f,c.keys) for f in cover)
        for a in self.live:
            length = min(t,a.end)-max(self.nu_time,a.start)
            if length>0:
                for x in members(a.support & visible):
                    self.local_y[x] += 5*c.values[x]*length/a.w
        intervals = []
        for x,y in self.next_version.items():
            if self.base_prices[x] and not self.block(cover,x) >> y & 1:
                intervals.append((self.birth[y],self.birth[x]))
        last, count = -1, 0
        for end, start in sorted(intervals):
            if start > last:
                last = end
                count += 1
        self.nu_integral += count * (t-self.nu_time)
        self.nu_peak = max(count,self.nu_peak)
        self.nu_time = t

    def event(self,c,before,fresh,a):
        self.charge_overlap(a.when,before,c)
        after=c.cover()
        assert union(after)==(1 << len(c.keys))-1
        for f in before | ({fresh} if fresh else set()):
            assert sum((f & g)==f for g in after)==1
        assert (after - before) <= {a.output}
        assert price(winners(a.output,c.keys),c.values) <= 2*(a.w+a.released_mass)
        removed = [z for z in self.live if z.support & a.released]
        assert all(z.support & a.released == z.support and z.end<=a.when for z in removed)
        assert sum(z.w for z in removed)==a.released_mass
        self.live = [z for z in self.live if not z.support & a.released]
        if a.w:
            self.live.append(a)
        self.nominal+=a.w
        self.retired+=a.released_mass
        assert self.nominal-self.retired==sum(p.g+p.p+sum(f.nominal for f in p.other) for p in c.groups)
        price_local=lambda f: price(winners(f,c.keys),c.values)
        first=0
        for p in c.groups:
            panel=union([p.main.ids,*(f.ids for f in p.other)])
            assert panel == ((1 << (first+panel.bit_count())) - (1 << first))
            first+=panel.bit_count()
            assert p.due>a.when and p.end-a.when<=p.g
            assert price_local(p.main.ids)<=p.main.nominal
            assert all(price_local(f.ids)<=f.nominal for f in p.other)
        assert c.archive == (1 << len(c.keys)) - (1 << first)
        assert not price_local(c.archive)
        # Check each obligation recorded BEFORE this event. A successful
        # first enlargement is outside the old destination and is disjoint
        # from earlier payments to the same obsolete version.
        for x,(atom,y,old) in list(self.pending.items()):
            new=self.block(after,y)
            if new==old:
                assert a.when<atom.start
                continue
            del self.pending[x]
            assert a.when<=atom.start
            if new>>x & 1:
                self.stats['fused']+=1
                continue
            gained=new ^ old
            assert price(gained,self.base_prices)>=atom.w
            assert not (self.spent.get(x,0)&gained)
            self.spent[x]=self.spent.get(x,0)|gained
            self.stats['distinct_gain']+=1
        if a.w:
            oldest=min(self.cuts[x] for x in members(a.support))
            assert all(old.seq<oldest or old.end<=a.start for old in self.positive)
            assert all(not (old.support&a.support) or old.end<=a.when for old in self.positive)
            self.positive.append(a)
            for x in members(a.support):
                if x not in self.next_version:
                    continue
                y=self.next_version[x]
                self.stats['stale']+=1
                if x in self.stale:
                    self.stats['repeat']+=1
                self.stale[x]+=c.values[x]
                self.final_stale[x]=c.values[x]
                assert x not in self.pending
                if a.output>>y & 1:
                    continue
                f=next(f for f in c.groups[-1].other if f.ids>>y & 1)
                assert f.end<=a.start
                self.pending[x]=(a,y,f.ids)
        if c.archive and (not self.archive or self.archive[-1][2] is not None):
            # Representative from a genuinely issued positive support if
            # the zero batch did not provide a fresh representative.
            options = list(members(fresh))
            if not options:
                options = [x for old in removed for x in members(old.support)]
            assert options
            assert all(self.cuts[options[0]]>z.seq or z.end<=a.when for z in self.positive)
            self.archive.append([options[0],a.when,None])
        elif not c.archive and self.archive and self.archive[-1][2] is None:
            self.archive[-1][2]=a.when
        self.history.append(a)

    def step(self,c):
        t=c.now-1
        out=c.cover()
        self.charge_overlap(c.now,out,c)
        self.actual+=len(out)+sum(price(winners(f,c.keys),c.values) for f in out-self.prev)
        self.prev=out
        y=[Q()]*len(c.values)
        for a in self.positive:
            dt=min(c.now,a.end)-max(t,a.start)
            if dt>0:
                for x in members(a.support):
                    y[x]+=5*self.row[x]*dt/a.w
        for x,start,end in self.archive:
            dt=max(0,min(c.now,end if end is not None else c.now)-max(t,start))
            y[x]+=dt
            self.local_y[x]+=dt
            self.zero_paid+=dt
        self.y.append(y)
        self.local_columns.append(self.local_y)
        local_running=[Q()]*len(c.values)
        running=[Q()]*len(c.values)
        for i in range(t,-1,-1):
            v=Q()
            local_v=Q()
            for x,w in enumerate(self.rows[i]):
                local_running[x]+=self.local_columns[i][x]
                local_v+=max(0,local_running[x]-(5*self.local_rows[i][x] if self.birth[x]<i else 0))
                running[x]+=self.y[i][x]
                v+=max(0,running[x]-(5*w if self.birth[x]<i else 0))
            assert local_v<=5*(c.now-i)
            assert v<=5*(c.now-i)
            self.stats['columns']+=1
        initial=sum(self.base_prices)
        for x,p in self.stale.items():
            assert p<=initial-self.base_prices[self.next_version[x]]+self.base_prices[x]
        assert sum(self.stale.values()) <= self.nu_integral + sum(self.final_stale.values())
        assert sum(self.final_stale.values()) <= initial
        live=self.nominal-self.retired
        assert self.actual+2*live<=5*self.nominal+self.zero_paid
        assert 5*self.nominal+self.zero_paid<=5*initial+sum(map(sum,self.y))+5*sum(self.stale.values())
        assert 5*self.nominal+self.zero_paid<=5*initial+sum(map(sum,self.local_columns))
        self.stats['prefixes']+=1


def play(rows):
    evidence=Evidence()
    c=Controller(evidence)
    for keys,values in rows:
        c.step(keys,values)
    return evidence


def random_rows(rng,n):
    values=[]
    for _ in range(n):
        keys=[rng.randrange(5) for _ in range(rng.choice([0,0,1,1,1,2,3]))]
        for i,v in enumerate(values):
            if rng.random()<.04:
                values[i]=rng.choice([0,Q(1,2)])*v
        values.extend(rng.choice([0,Q(1,2),1,2,3,4,7,9,13]) for _ in keys)
        yield keys,tuple(values)


def seed_rows():
    events={0:9,3:4,6:9,7:8,8:4,10:25,23:12,25:40,55:10}
    weights=[]
    for t in range(69):
        keys=[]
        if t in events:
            weights.append(events[t])
            keys=[0 if t==3 else t]
        yield keys,tuple(weights)


if __name__=='__main__':
    p=ArgumentParser()
    p.add_argument('--random',type=int,default=500)
    p.add_argument('--seed',type=int,default=811099)
    args=p.parse_args()
    assert __debug__
    print('arguments',vars(args),flush=True)
    rng=Random(args.seed)
    test=play(seed_rows())
    assert test.stale[0]==27
    print('seed stale charge',str(test.stale[0]),'initial',str(sum(test.base_prices)),flush=True)
    stats=test.stats
    peak=test.nu_peak
    for i in range(args.random):
        trace=list(random_rows(rng,rng.randrange(4,26)))
        try:
            audited=play(trace)
            stats.update(audited.stats)
            peak=max(peak,audited.nu_peak)
        except AssertionError:
            print('failure',i,trace,flush=True)
            raise
    print('audited',args.random+1,dict(sorted(stats.items())))
    print('max unresolved disjoint intervals',peak)
    print('PASSED')
