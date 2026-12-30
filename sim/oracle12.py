"""Deterministic General Min-Sum with interval price queries.

Assumes R1 (subadditivity), R2 (suffix monotonicity except full U), R3
(prices never rise for an available set). The scheduler only queries
intervals of whole batches, never the price of a disconnected merge.
Files are bit masks over nonempty batches, not individual version IDs.
Durations and credits are integers. With approximate=True, the oracle need
only return a natural number z with |z - 128 * price| <= 1. Even adversarial,
inconsistent last-place errors across intervals and steps are permitted.
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import Callable, Iterable

from .model import Trace, amount, members, union, validate

UNITS = 64
TICKS = 3072
SERVICE = 9       # alpha = 3/16, in ticks per integer price unit
LEAD = 16         # h = 1/3
# kappa=5/2, rho=1/3, gamma=65/64. No numerical logarithms in the controller.


@dataclass(slots=True, eq=False)
class Part:
    duty: int
    witness: int
    mass: int
    due: int                  # -1 denotes a packet


@dataclass(slots=True, eq=False)
class File:
    parts: list[Part]
    surface: int
    mass: int
    due: int

    @classmethod
    def build(cls, parts, surface):
        return cls(parts, surface, sum(p.mass for p in parts), max(p.due for p in parts))

    def content(self):
        live = [p for p in self.parts if p.duty]
        return union(p.duty for p in live), union(p.witness for p in live), sum(p.mass for p in live)


@dataclass(slots=True, eq=False)
class Pool:
    end: int
    files: list[File]
    wake: int
    targets: tuple[File, ...]
    extra: File | None = None

    def all_files(self):
        yield from self.files
        if self.extra is not None:
            yield self.extra


@dataclass(slots=True)
class Stats:
    calls: int = 0
    max_calls: int = 0
    screens: int = 0
    canceled: int = 0
    cancellations: int = 0
    starts: int = 0
    handed: int = 0
    doubled: int = 0
    skipped: int = 0
    births: int = 0
    packets: int = 0
    removals: int = 0
    active: int = 0        # cumulative W, including renewals
    overwritten: int = 0
    premixed: int = 0
    peak_files: int = 0


def screen(prefix, cost, budget):
    """prefix[j] is the sum of eligible *frozen* masses in old suffix j.

    Return the first selected suffix and the already queried price.
    The right endpoint of every visited bucket is the smallest set in it.
    """
    j, n = 0, len(prefix)
    while j < n and prefix[j] > budget:
        first = j
        while j+1 < n and prefix[j+1]*65 >= prefix[first]*64:
            j += 1
        right = j
        threshold = 2 * prefix[right]
        price = cost(right)
        if 5*price < threshold:
            # The exact upper envelope (UNITS * true cost + offset)
            # is monotone. No monotonicity of the observations is needed.
            lo, hi = first, right
            while lo < hi:
                mid = (lo+hi)//2
                estimate = cost(mid)
                if 5*estimate < threshold:
                    hi, price = mid, estimate
                else:
                    lo = mid+1
            return lo, price
        j += 1
    return None


class Suffix12:
    """Advance one query step. A True flag adds one entire nonempty batch.

    price(a, b) returns the cost at this step of nonempty batches [a,b),
    with indices starting from zero and empty steps omitted. Its value is
    irrelevant between arrivals and is not retained for a later query.
    """

    def __init__(self, *, skip=True, audit=False, approximate=False):
        self.scale = 2 if approximate else 1
        self.pools: list[Pool] = []
        self.t = self.m = 0
        self.skip, self.audit = skip, audit
        self.stats = Stats()

    def _screen(self, cost):
        old = self.m-1
        if not old:
            return
        loads = [0]*old
        live = []
        for pool in self.pools:
            for f in pool.files:
                for p in f.parts:
                    if not p.duty or p.due < 0:
                        continue
                    first = (p.duty & -p.duty).bit_length()-1
                    loads[first] += p.mass
                    live.append((first, p, pool))
        for j in range(old-2, -1, -1):
            loads[j] += loads[j+1]
        assert loads[0] <= self.stats.births
        self.stats.screens += 1
        limit = self.stats.births//(64*self.m*(self.m+1))
        chosen = screen(loads, lambda j: cost(j, old), limit)
        if chosen is not None:
            j, p = chosen
            affected = [(a, pool) for i, a, pool in live if i >= j]
            holder = max((pool for _,pool in affected), key=lambda pool: pool.end)
            duty = union(a.duty for a,_ in affected)
            witness = (1 << old) - (1 << j)
            canceled = sum(a.mass for a,_ in affected)
            assert duty and canceled == loads[j] and 5*p < 2*canceled
            self.stats.canceled += canceled
            self.stats.packets += p
            self.stats.cancellations += 1
            packet = Part(duty,witness,p,-1)
            for a,_ in affected:
                a.duty = a.witness = 0
            prior = holder.extra
            if prior:
                assert not prior.surface & ~witness
                packet.duty |= prior.parts[0].duty
                packet.mass += prior.mass
                self.stats.overwritten += 1
            holder.extra = File.build([packet],witness)
            assert 5*self.stats.packets <= 2*self.stats.canceled
        if self.audit:
            # No extra oracle calls, even in audit mode.
            new = sum(a.mass for _,a,_ in live if a.duty)
            assert new <= loads[0] <= self.stats.births

    def _materialize(self, front):
        if len(front) == 1:
            return front[0]
        parts = [a for f in front for a in f.parts]
        image = union(a.witness for a in parts if a.duty)
        self.stats.premixed += sum(f.mass for f in front)
        return File.build(parts,image)

    def _book(self, now, end, files):
        if not files:
            assert now == end
            return
        files.sort(key=lambda f: f.due)
        a = k = 0
        for f in files:
            if LEAD*(a+f.mass) >= end-max(now,f.due):
                break
            a += f.mass
            k += 1
        assert k < len(files)
        other = files[k]
        d = max(now,other.due)
        if k:
            front = self._materialize(files[:k])
            files = [front] + files[k:]
            if end-LEAD*a <= d:
                targets = (front,)
                wake = end-LEAD*a
            else:
                wake = d
                small,big = (front,other) if a <= other.mass else (other,front)
                targets = (big,) if 3*small.mass < big.mass else (small,big)
        else:
            wake,targets = d,(other,)
        assert now <= wake <= end and all(f.due <= wake for f in targets)
        self.pools.append(Pool(end,files,wake,targets))

    def _activate(self, duty, witness, mass, surface, start, files):
        assert duty and not duty & ~surface and not duty & ~witness and mass
        end = start + SERVICE*mass
        self.stats.starts += 1
        self.stats.active += mass
        a = Part(duty,witness,mass,end)
        files.append(File.build([a],surface))
        kept = []
        for pool in self.pools:
            if pool.end <= end:
                files.extend(pool.all_files())
            else:
                kept.append(pool)
        self.pools = kept
        return end

    def _jump(self, pool, stop):
        """Batch an isolated single-file renewal chain, retaining all ties."""
        if not self.skip or len(pool.files) != 1 or pool.extra or pool.end != pool.wake:
            return False
        f = pool.files[0]
        duty,witness,mass = f.content()
        if not mass:
            return False
        period = SERVICE*mass
        times = (stop-1-pool.end)//period+1
        for other in self.pools:
            times = min(times, (other.wake-1-pool.end)//period+1,
                        (other.end-1-pool.end)//period)
        if times < 2:
            return False
        self.stats.handed += f.mass + (times-1)*mass
        self.stats.active += times*mass
        self.stats.starts += times
        self.stats.skipped += times
        end = pool.end + times*period
        new = File.build([Part(duty,witness,mass,end)], f.surface)
        self.pools.append(Pool(end,[new],end,(new,)))
        return True

    def _fire(self, pool, stop):
        if self._jump(pool,stop):
            return
        now, end = pool.wake, pool.end
        work = list(pool.all_files())
        self.stats.doubled += int(len(pool.targets)==2)
        for f in pool.targets:
            work.remove(f)
            duty,witness,mass = f.content()
            self.stats.handed += f.mass
            if duty:
                end = self._activate(duty,witness,mass,f.surface,end,work)
            else:
                self.stats.removals += 1
        self._book(now,end,work)

    def advance(self, fresh: bool, price: Callable | None = None):
        def quantized(a,b):
            return int(amount(price(a,b))*UNITS*self.scale)
        return self.advance_observed(fresh,quantized if price is not None else None)

    def advance_floor(self, fresh: bool, oracle: Callable[[int,int],int] | None = None):
        """Integer-only API. Oracle gives floor(64*w) for the queried interval."""
        if self.scale!=1:
            raise ValueError("use advance_observed for approximate=True")
        return self.advance_observed(fresh,oracle)

    def advance_observed(self, fresh: bool, oracle: Callable[[int,int],int] | None = None):
        """Integer observation for each requested interval, before adding 1.

        With approximate=False, require floor(64 * price). With
        approximate=True, require |z - 128 * price| <= 1.
        """
        if not isinstance(fresh,bool):
            raise TypeError("fresh indicates a nonempty batch")
        if fresh and oracle is None:
            raise ValueError("missing interval prices")
        now = self.t*TICKS*self.scale
        if fresh:
            self.m += 1
            prices = {}
            def cost(a,b):
                if (a,b) not in prices:
                    assert 0 <= a < b <= self.m
                    w = oracle(a,b)
                    if type(w) is not int or w < 0:
                        raise ValueError("expected an unsigned integer price observation")
                    prices[a,b] = w+1
                return prices[a,b]
            item, all_items = 1 << (self.m-1), (1 << self.m)-1
            # The full universe is the exceptional case of R2.
            small, full = cost(self.m-1,self.m), cost(0,self.m)
            value, witness = (small,item) if small <= full else (full,all_items)
            self.stats.births += value
            self._screen(cost)
            self.stats.calls += len(prices)
            self.stats.max_calls = max(self.stats.max_calls,len(prices))
            pending = []
            end = self._activate(item, witness, value, witness, now, pending)
            self._book(now,end,pending)
        stop = now+TICKS*self.scale
        while self.pools:
            pool = min(self.pools,key=lambda p:(p.wake,p.end))
            if pool.wake >= stop:
                break
            self.pools.remove(pool)
            self._fire(pool,stop)
        self.t += 1
        files = [f for pool in self.pools for f in pool.all_files()]
        self.stats.peak_files = max(self.stats.peak_files,len(files))
        if self.audit:
            self._verify(files)
        return tuple(dict.fromkeys(f.surface for f in files if f.surface))

    def _verify(self, files):
        st = self.stats
        assert len({p.end for p in self.pools})==len(self.pools)
        assert st.handed + sum(f.mass for f in files) == st.active + st.packets
        assert 3*st.packets <= 2*st.births
        used = 0
        for f in files:
            duty, witness, live = f.content()
            assert not used & duty and not duty & ~f.surface and not duty & ~witness
            assert live <= f.mass and bool(live)==bool(duty)
            used |= duty
        assert used == (1 << self.m)-1


def from_tables(rows: Iterable):
    """Independent scorer for dense instances only. Pricing is never used for selection."""
    policy = Suffix12(audit=True)
    path, prev, offsets = [], set(), [0]
    write = read = peak = prev_n = count = 0
    for row in rows:
        n = len(row).bit_length()-1
        if 1 << n != len(row) or n < prev_n:
            raise ValueError("invalid table dimensions")
        fresh = n > prev_n
        if fresh:
            offsets.append(n)
        actual = policy.advance(fresh,lambda a,b:row[(1 << offsets[b])-(1 << offsets[a])])
        lookup = [(1 << b)-(1 << a) for a,b in zip(offsets,offsets[1:])]
        expanded = tuple(union(lookup[b.bit_length()-1] for b in members(s)) for s in actual)
        validate(expanded, (1 << n)-1)
        added = set(expanded)-prev
        paid = sum(row[s] for s in added)
        path.append(expanded)
        write += paid
        peak = max(peak,paid)
        read += len(expanded)
        prev = set(expanded)
        prev_n = n
        count += len(added)
    return Trace(write,read,tuple(path),None,max(map(len,path),default=0),peak,count,len(path))
