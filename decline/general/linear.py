"""Three interval queries per nonempty batch for R1/R2/R3 Min-Sum.

All masks here are over nonempty batches. Four clock ticks per unit of
lookahead, one per unit of service, 1024 per input step. A mass unit
costs 1/64. The online policy retains no price history.
"""
from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
from typing import Callable

from sim.model import amount, union, validate

TICKS = 1024
UNITS = 64


@dataclass(frozen=True, slots=True, eq=False)
class Token:
    duty: int
    witness: int
    mass: int

    @property
    def age(self):
        return (self.duty & -self.duty).bit_length()-1


@dataclass(slots=True, eq=False)
class Part:
    token: Token | None
    mass: int
    due: int
    issued: int
    service: int
    number: int


@dataclass(slots=True, eq=False)
class File:
    parts: list[Part]
    surface: int
    mass: int
    due: int

    @classmethod
    def make(cls, parts, surface):
        return cls(parts, surface, sum(p.mass for p in parts), max(p.due for p in parts))

    def tokens(self):
        return [p.token for p in self.parts if p.token]


@dataclass(slots=True, eq=False)
class Pool:
    end: int
    files: list[File]
    wake: int
    targets: tuple[File, ...]
    extra: File | None = None

    def all_files(self):
        yield from self.files
        if self.extra:
            yield self.extra


def crossed(x, z):
    """Only scale L whose odd multiple is crossed and satisfies z < L."""
    if not z:
        return 0
    h = 1 << ((x ^ (x+z)).bit_length()-1)
    return h if h > z else 0


class Three:
    """Online interface equivalent to Suffix12.advance and .advance_floor.

    history=True records a proof trace, never used by the scheduler. It
    disables singleton period jumps so every payment can be checked.
    """

    max_queries = 3
    packet_contains_fresh = False

    def __init__(self, *, history=False, audit=False):
        self.pools: list[Pool] = []
        self.t = self.m = self.clock = 0
        self.last = self.increment = 0
        self.stats = Counter()
        self.history = history
        self.audit = audit
        if history:
            self.snapshots, self.retired, self.issues = [], [], []

    def _materialize(self, front):
        if len(front) == 1:
            return front[0]
        parts = [p for f in front for p in f.parts]
        surface = union(p.token.witness for p in parts if p.token)
        self.stats['mixed'] += sum(f.mass for f in front)
        return File.make(parts, surface)

    def _book(self, now, end, files):
        if not files:
            assert now == end
            return
        files.sort(key=lambda f: f.due)
        a = k = 0
        for f in files:
            if 4*(a+f.mass) >= end-max(now, f.due):
                break
            a += f.mass
            k += 1
        assert k < len(files)
        other = files[k]
        d = max(now, other.due)
        if k:
            front = self._materialize(files[:k])
            files = [front] + files[k:]
            if end-4*a <= d:
                wake, targets = end-4*a, (front,)
            else:
                wake = d
                r,q = (front,other) if a<=other.mass else (other,front)
                targets = (q,) if 4*r.mass < q.mass else (r,q)
        else:
            wake, targets = d, (other,)
        assert now<=wake<=end and all(f.due<=wake for f in targets)
        self.pools.append(Pool(end, files, wake, targets))

    def _activate(self, tokens, surface, start, files):
        assert tokens and all(not x.duty & ~surface for x in tokens)
        end = start + sum(x.mass for x in tokens)
        self.stats['W'] += end-start
        self.stats['issued'] += 1
        number = self.stats['issued']
        parts = [Part(x,x.mass,end,self.m,start,number) for x in tokens]
        files.append(File.make(parts,surface))
        if self.history:
            self.issues.append((number,self.m,start,end,tuple(tokens)))
        kept = []
        for pool in self.pools:
            if pool.end <= end:
                files.extend(pool.all_files())
            else:
                kept.append(pool)
        self.pools = kept
        return end

    def _jump(self, pool, stop):
        if self.history or len(pool.files)!=1 or pool.extra or pool.wake!=pool.end:
            return False
        f = pool.files[0]
        tokens = f.tokens()
        period = sum(x.mass for x in tokens)
        if not period:
            return False
        times = (stop-1-pool.end)//period+1
        for other in self.pools:
            times = min(times, (other.wake-1-pool.end)//period+1,
                        (other.end-1-pool.end)//period)
        if times < 2:
            return False
        self.stats['skipped'] += times
        self.stats['handed'] += f.mass + (times-1)*period
        self.stats['issued'] += times-1
        self.stats['W'] += (times-1)*period
        files = []
        end = self._activate(tokens,f.surface,pool.end+(times-1)*period,files)
        assert len(files)==1
        self._book(end-period,end,files)
        return True

    def _fire(self, pool, stop):
        if self._jump(pool,stop):
            return
        files = list(pool.all_files())
        end = pool.end
        self.stats['pairs'] += int(len(pool.targets)==2)
        for f in pool.targets:
            files.remove(f)
            self.stats['handed'] += f.mass
            tokens = f.tokens()
            if tokens:
                if self.history:
                    self.retired.extend((p,self.m,pool.wake) for p in f.parts
                                        if p.token and p.due>=0)
                end = self._activate(tokens,f.surface,end,files)
            else:
                self.stats['ghosts'] += 1
        self._book(pool.wake,end,files)

    def _cancel(self, live, old, start, price, witness=None):
        chosen = [(p,pool) for p,pool in live if p.token.age >= start]
        holder = max((pool for _,pool in chosen),key=lambda pool:pool.end)
        duty = union(p.token.duty for p,_ in chosen)
        mass = sum(p.mass for p,_ in chosen)
        if witness is None:
            witness = (1 << old)-(1 << start)
        if self.packet_contains_fresh:
            duty |= 1<<old
            assert price < mass
        else:
            assert 2*price < mass
        assert duty and not duty & ~witness
        self.stats['K'] += mass
        self.stats['P'] += price
        self.stats['hits'] += 1
        if holder.extra:
            self.stats['replaced'] += 1
        for p,_ in chosen:
            p.token = None
        for pool in self.pools:
            if pool.extra and not pool.extra.parts[0].token:
                self.stats['discarded'] += pool.extra.mass
                pool.extra = None
        assert not holder.extra
        packet = Token(duty,witness,price)
        holder.extra = File.make([Part(packet,price,-1,-1,-1,-1)],witness)
        return mass

    def _screen(self, price):
        old = self.m-1
        delta = self.increment + 40*UNITS*(self.t-self.last) if old else 0
        layer = crossed(self.clock,delta)
        self.clock += delta
        self.last = self.t
        start, value, canceled = None, None, 0
        if not layer and not self.history:
            return 0
        live = [(p,pool) for pool in self.pools for f in pool.all_files()
                for p in f.parts if p.token]
        tokens = tuple(p.token for p,_ in live) if self.history else ()
        if layer:
            self.stats['crossings'] += 1
            weights = [0]*old
            for p,_ in live:
                weights[p.token.age] += p.mass
            total = 0
            for j in range(old-1,-1,-1):
                total += weights[j]
                if 3*total >= 2*layer:
                    start = j
                    value = price(j,old)
                    if 3*value < layer:
                        canceled = self._cancel(live,old,j,value)
                    break
        if self.history:
            self.snapshots.append((self.t,self.clock,delta,layer,tokens,
                                   start,value,canceled))
        return canceled

    def _verify(self, files):
        s = self.stats
        assert len({p.end for p in self.pools}) == len(self.pools)
        assert s['handed'] + s['discarded'] + sum(f.mass for f in files) == s['W'] + s['P']
        assert (2-self.packet_contains_fresh)*s['P'] <= s['K'] <= s['B0'] + s['P']
        used = live = 0
        for f in files:
            assert f.due == max(p.due for p in f.parts)
            for token in f.tokens():
                assert not token.duty & (used | ~f.surface | ~token.witness)
                used |= token.duty
                live += token.mass
        assert live+s['K']==s['B0']+s['P']
        assert used==(1<<self.m)-1 and s['calls']<=self.max_queries*self.m

    def _decision(self, price):
        batch,universe = 1<<(self.m-1),(1<<self.m)-1
        value,witness = min((price(self.m-1,self.m),batch),(price(0,self.m),universe))
        return value,witness,self._screen(price)

    def advance(self, fresh: bool, price: Callable | None = None):
        def floor(a,b):
            return int(UNITS*amount(price(a,b)))
        return self.advance_floor(fresh, floor if price is not None else None)

    def advance_observed(self, fresh: bool, oracle: Callable | None = None):
        """Accept nonnegative observations z satisfying |z-128*cost| <= 1."""
        def half(a,b):
            z = oracle(a,b)
            if type(z) is not int or z<0:
                raise ValueError("expected an unsigned price observation")
            return z//2
        return self.advance_floor(fresh, half if oracle is not None else None)

    def advance_floor(self, fresh: bool, oracle: Callable | None = None):
        """oracle(a,b) returns floor(64 * price) on nonempty batch ranks [a,b)."""
        if type(fresh) is not bool or (fresh and oracle is None):
            raise ValueError("fresh is a boolean and a new batch requires an oracle")
        now = self.t*TICKS
        if fresh:
            self.m += 1
            cache = {}
            def price(a,b):
                if (a,b) not in cache:
                    assert 0<=a<b<=self.m
                    q = oracle(a,b)
                    if type(q) is not int or q<0:
                        raise ValueError("expected an unsigned floor quotation")
                    cache[a,b] = q+1
                return cache[a,b]
            batch = 1<<(self.m-1)
            value,witness,canceled = self._decision(price)
            self.increment = 14*value+9*canceled
            self.stats['B0'] += value
            self.stats['calls'] += len(cache)
            self.stats['peak_calls'] = max(self.stats['peak_calls'],len(cache))
            assert len(cache)<=self.max_queries
            files = []
            end = self._activate([Token(batch,witness,value)],witness,now,files)
            self._book(now,end,files)
        stop = now+TICKS
        while self.pools:
            pool = min(self.pools,key=lambda p:(p.wake,p.end))
            if pool.wake >= stop:
                break
            self.pools.remove(pool)
            self._fire(pool,stop)
        self.t += 1
        files = [f for pool in self.pools for f in pool.all_files()]
        if self.audit:
            self._verify(files)
        actual = tuple(dict.fromkeys(f.surface for f in files if f.surface))
        return validate(actual,(1<<self.m)-1)


class Two(Three):
    """At most two quotes per fresh step. A low full price may witness an old packet."""

    max_queries = 2

    def _decision(self,price):
        old = self.m-1
        batch,universe = 1<<old,(1<<self.m)-1
        fresh = price(old,self.m)
        delta = self.increment + 40*UNITS*(self.t-self.last) if old else 0
        layer = crossed(self.clock,delta)
        self.clock += delta
        self.last = self.t
        live = self._live() if layer or self.history else []
        tokens = tuple(p.token for p,_ in live) if self.history else ()
        start,quote,canceled = None,None,0
        if layer:
            self.stats['crossings'] += 1
            total = 0
            for p,_ in sorted(live,key=lambda v:-v[0].token.age):
                total += p.mass
                if 3*total>=2*layer:
                    start=p.token.age
                    break
        if start is not None and 18*fresh < layer:
            mode='old'
            value,witness=fresh,batch
            quote = price(start,old)
            if 3*quote<layer:
                canceled=self._cancel(live,old,start,quote)
        else:
            full=price(0,self.m)
            value,witness=min((fresh,batch),(full,universe))
            mode='idle' if start is None else 'full'
            if start is not None:
                quote=full
                if 3*full<layer:
                    canceled=self._cancel(live,old,start,full,universe)
        self.stats[mode]+=1
        self.stats[mode+'_hits']+=int(bool(canceled))
        if self.history:
            self.snapshots.append((self.t,self.clock,delta,layer,tokens,
                                   start,quote,canceled,mode,value,fresh))
        return value,witness,canceled

    def _live(self):
        return [(p,pool) for pool in self.pools for f in pool.all_files()
                for p in f.parts if p.token]
