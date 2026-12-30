"""General Min-Sum. Exact reference implementation for finite set-price tables.

The tables may be non-monotone under inclusion. A record set is a bit mask.
At step t, prices[0:2**n] specify prices for every subset of the n versions
already born. There is no lookahead. A regular auxiliary file holds at most
one immutable main component and one immutable extra component. See
research/GENERAL.md. This implementation includes expensive proof monitors.
"""
from __future__ import annotations

from collections import Counter
from dataclasses import dataclass, field
from fractions import Fraction as Q

from .model import amount, members, union, validate, Trace


def envelope(prices, previous=(), check=True):
    """Return c and a frozen possible realizing set for each virtual component.

    To audit subadditivity of arbitrary nonmonotone tables, overlapping pairs
    must be checked as well. In large examples use a proved oracle + check=False.
    No R2 hypothesis is needed.
    """
    w = tuple(amount(i) for i in prices)
    n = len(w)
    if not n or n & (n-1) or n < len(previous):
        raise ValueError("prices must have nondecreasing, power-of-two length")
    if any(x > y for x,y in zip(w,previous)):
        raise ValueError("temporal price increase (R3)")
    if check:
        for i, x in enumerate(w):
            for j in range(i):
                if w[i | j] > x + w[j]:
                    raise ValueError(f"subadditivity violation (R1) at {i}, {j}")
    c, witness = list(w), list(range(n))
    c[0] = 0
    for mask in range(n-1,0,-1):
        for b in members(n-1-mask):
            if c[mask | b] < c[mask]:
                c[mask] = c[mask | b]
                witness[mask] = witness[mask | b]
    return w, tuple(c), tuple(witness)


@dataclass(slots=True,eq=False)
class Atom:
    uid: int
    mask: int
    issue: int            # input frame, starting from 0
    issued_at: Q
    wait: Q
    mass: Q
    end: Q
    oldest: int
    canceled: bool = False
    retire: int | None = None
    event: int | None = None

    @property
    def life(self):
        return self.end - self.issued_at

    @property
    def start(self):
        return self.issued_at + self.wait


@dataclass(slots=True,eq=False)
class File:
    uid: int
    atoms: list[Atom]
    bundles: list[tuple[int,Q]]
    main: int
    extra: int = 0
    extra_duty: int = 0
    start_suffix: int = 0

    @property
    def end(self):
        return max(a.end for a in self.atoms)

    @property
    def mass(self):
        return sum(a.mass for a in self.atoms) + sum(p for _, p in self.bundles)

    @property
    def duty(self):
        return (union(a.mask for a in self.atoms if not a.canceled)
                | union(mask for mask,_ in self.bundles))

    def eligible(self, suffix):
        return [a for a in self.atoms if not a.canceled and a.mask & suffix == a.mask]


@dataclass(slots=True,eq=False)
class Pool:
    owner: Atom
    files: list[File] = field(default_factory=list)

    @property
    def end(self):
        return self.owner.end

    def trigger(self, now, h):
        return self.end <= now or sum(
            f.mass for f in self.files if f.end <= now) * h >= self.owner.life


class General:
    """Causal scheduler, including the optional direct simulator adapter step()."""
    alpha = Q(1, 7)
    h = Q(1, 4)
    kappa = 3
    lift = False

    def __init__(self, *, check=True):
        self.check = check
        self.t = -1
        self.u = 0
        self.now = Q(0)
        self.w = ()
        self.c = self.real = ()
        self.rows = []
        self.crows = []
        self.batches = []
        self.snapshots = []
        self.atoms = []
        self.pools = []
        self.stats = Counter()
        self.W = self.P = self.V = self.retired = self.B0 = self.M0 = Q(0)
        self.build = self.paid = self.hired = self.virtual = Q(0)
        self.areas = self.master = Q(0)
        self.read = 0
        self.path = []
        self.archive = self.zero = 0
        self.fences = {}
        self.clock = {}
        self.files_created = self.events = 0

    def make_file(self, atoms, bundles):
        self.files_created += 1
        x = union(a.mask for a in atoms if not a.canceled) | union(s for s,_ in bundles)
        self.paid += self.c[x]
        f = File(self.files_created, atoms, bundles, self.real[x])
        assert self.c[x] <= f.mass
        return f

    def files(self):
        return [f for p in self.pools for f in p.files]

    def suffixes(self):
        s = self.u
        for batch in self.batches:
            if batch:
                yield s
                s ^= batch

    def screen(self):
        """One pass suffices. Canceling can only shrink the remaining tests."""
        for suffix in self.suffixes():
            price = self.c[suffix]
            selected = [(f, p, f.eligible(suffix)) for p in self.pools for f in p.files]
            selected = [(f,p,es) for f,p,es in selected if es]
            bill = sum(self.c[union(a.mask for a in es)] for _,_,es in selected)
            if bill <= self.kappa*price:
                continue
            receiver,holder,_ = max(selected, key=lambda row:(row[1].end,row[0].uid))
            chosen = [a for _,_,es in selected for a in es]
            assert bill <= sum(a.mass for a in chosen)
            x = union(a.mask for a in chosen)
            for a in chosen:
                a.canceled = True
            if receiver.extra_duty:
                assert receiver.start_suffix & ~suffix == 0
                self.stats["replaces_extra"] += 1
            self.stats["cancellations"] += 1
            self.stats["canceled_atoms"] += len(chosen)
            self.stats["canceled_while_live"] += sum(a.end > self.now for a in chosen)
            self.stats["zero_price_bundles"] += int(price == 0)
            for b in members(x):
                assert self.fences[b] <= holder.end
            receiver.extra_duty |= x
            receiver.start_suffix = suffix
            assert not (receiver.extra_duty & ~suffix)
            receiver.bundles.append((x,price))
            receiver.extra = self.real[receiver.extra_duty]
            self.paid += self.c[receiver.extra_duty]
            self.P += price
            assert self.c[receiver.extra_duty] <= price
            assert self.P*self.kappa <= self.W
        files = self.files()
        for suffix in self.suffixes():
            assert sum(self.c[union(a.mask for a in f.eligible(suffix))]
                       for f in files) <= self.kappa*self.c[suffix]
        self.snapshots.append({a.uid:f.uid for f in files for a in f.atoms if not a.canceled})
        self.state(self.u ^ self.batches[-1], stable=False)

    def pack(self,p):
        assert not p.trigger(self.now, self.h)
        budget = p.owner.life / self.h
        amount_in = Q(0)
        p.files.sort(key=lambda f: (f.end,f.uid))
        n = 0
        for f in p.files:
            if amount_in + f.mass >= budget:
                break
            amount_in += f.mass
            n += 1
        if n >= 2:
            part = p.files[:n]
            new = self.make_file([a for f in part for a in f.atoms],
                                 [b for f in part for b in f.bundles])
            assert new.mass == amount_in < budget
            p.files[:n] = [new]
            self.stats["packs"] += 1
            self.stats["packs_with_extra"] += int(any(f.extra for f in part))

    def flush(self, triggered, fresh):
        self.events += 1
        start = self.now
        removed = []
        for p in triggered:
            mature = [f for f in p.files if f.end <= self.now]
            removed.extend(mature)
            p.files = [f for f in p.files if f.end > self.now]
            if p.files:
                assert p.owner.life <= sum(f.mass for f in mature) * self.h
                start = max(start,p.end)
                self.stats["early_pools"] += 1
            else:
                self.pools.remove(p)
        m = sum(f.mass for f in removed)
        self.retired += m
        for f in removed:
            for old in f.atoms:
                assert old.retire is None and old.end <= self.now
                old.retire, old.event = self.t, self.events
        x = union(f.duty for f in removed) | fresh
        w = self.c[x]
        v = start-self.now
        assert m*self.h >= v and (removed or fresh)
        if not w:
            self.M0 += m
            if x:
                self.zero |= x
                assert not self.c[self.zero]
                self.archive = self.real[self.zero]
            else:
                self.stats["ghost_releases"] += 1
            for p in triggered:
                if p.files:
                    self.pack(p)
            self.stats["zero_rounds"] += 1
            return
        self.W += w
        self.V += v
        end = start + self.alpha*w
        a = Atom(len(self.atoms),x,self.t,self.now,v,w,end,x & -x)
        for b in members(x):
            assert self.fences.get(b,0) <= start
            # A canceled timer may remain live and ghostly. The next service
            # must still follow the prior timer's end, not necessarily its issue.
            assert self.clock.get(b,0) <= start
            self.clock[b] = end
        for b in members(self.u ^ self.zero):
            self.fences[b] = max(self.fences.get(b,0),end)
        self.atoms.append(a)
        files = [self.make_file([a],[])]
        files.extend(f for p in self.pools if p.end <= end for f in p.files)
        self.pools = [p for p in self.pools if p.end > end]
        pool = Pool(a, files)
        self.pools.append(pool)
        if not pool.trigger(self.now,self.h):
            self.pack(pool)
        else:
            self.stats["immediate"] += 1

    def state(self, universe, *, stable):
        seen = self.zero
        atoms = set()
        for p in self.pools:
            assert any(p.owner in f.atoms for f in p.files)
            if stable:
                assert not p.trigger(self.now, self.h)
                assert sum(f.end<=self.now for f in p.files) <= 1
            for f in p.files:
                assert f.end <= p.end and not f.duty & seen
                assert f.duty & ~(f.main | f.extra) == 0
                assert self.c[f.duty] <= f.mass
                for b in members(f.duty):
                    assert self.fences[b] <= p.end
                seen |= f.duty
                for a in f.atoms:
                    assert a.retire is None and a not in atoms
                    atoms.add(a)
        assert seen == universe
        assert self.retired + sum(f.mass for f in self.files()) == self.W + self.P
        if stable:
            assert len(self.files()) <= len(self.pools)+sum(a.end>self.now for a in atoms)
        self.stats["states"] += 1

    def advance(self, prices):
        self.w,self.c,self.real = envelope(prices,self.w,self.check)
        self.rows.append(self.w)
        self.crows.append(self.c)
        self.t += 1
        assert self.now == self.t
        old,self.u = self.u,len(self.w)-1
        fresh = self.u ^ old
        self.B0 += self.c[fresh]
        self.batches.append(fresh)
        self.screen()
        while self.now < self.t+1:
            act = [p for p in self.pools if p.trigger(self.now,self.h)]
            if act or fresh:
                old_count = len(self.files())
                self.flush(act,fresh)
                assert len(self.files()) <= old_count + bool(fresh)
                fresh = 0
                self.state(self.u,stable=False)
                continue
            self.state(self.u,stable=True)
            files = self.files()
            stop = min([Q(self.t+1)] + [f.end for f in files if f.end>self.now])
            dt = stop-self.now
            self.master += dt*len(self.pools)
            self.areas += sum(max(0,min(a.end,stop)-self.now)
                              for f in files for a in f.atoms)
            self.virtual += dt*len(files)
            self.now = stop
        cover = tuple(sorted({z for f in self.files() for z in (f.main,f.extra) if z}
                             | ({self.archive} if self.archive else set())))
        validate(cover, self.u)
        prev = self.path[-1] if self.path else ()
        self.build += sum(self.w[x] for x in cover if x not in prev)
        self.read += len(cover)
        self.path.append(cover)
        assert self.build <= self.paid <= (2+self.alpha/self.h)*self.W+2*self.P
        assert self.M0+self.V/self.h <= self.W+self.P
        assert self.master <= self.alpha*self.W
        assert self.areas <= self.V+self.alpha*self.W
        assert self.virtual <= self.areas+self.master <= self.V+2*self.alpha*self.W
        self.hired += bool(self.u)
        assert self.read <= 2*self.virtual + self.hired
        self.stats["prefixes"] += 1
        return cover

    def step(self, t, batch, cover, weight):
        if t != self.t+2 or self.u & batch:
            raise ValueError("frames must be consecutive with a disjoint batch")
        return self.advance([weight(s) for s in range((self.u | batch)+1)])

    def trace(self):
        return Trace(self.build,self.read,tuple(self.path), steps=len(self.path),
                     max_components=max(map(len,self.path),default=0))


def run_tables(prices, *, check=True):
    policy = General(check=check)
    for table in prices:
        policy.advance(table)
    return policy
