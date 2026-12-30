"""Deferred interval screens. Linear total value queries and ratio below 12.

All real prices are supplied as floor(256 * price). The callbacks may be
used on empty steps. history=True retains a payment trace and simulates
every activation, instead of jumping over isolated singleton renewals.
"""
from __future__ import annotations

from collections import Counter, deque
from dataclasses import dataclass, field
from typing import Callable

from .linear import Token, Part, File
from sim.model import amount, union, validate

UNITS = 256
BASE = 2325
SERVICE = 434
LEAD = 750
TICKS = BASE*UNITS
SCALE = 16384
GRID = 128
KEEP = 14


@dataclass(slots=True, eq=False)
class Pool:
    end: int
    files: list[File]
    wake: int
    targets: tuple[File, ...]
    extras: list[File] = field(default_factory=list)

    def all_files(self):
        yield from self.files
        yield from self.extras


def layers(Y,z):
    """Odd-multiple boundaries of epsilon L, except gigantic movements."""
    if not z:
        return
    x,step = SCALE*Y,SCALE*z
    high = 1 << ((x^(x+step)).bit_length()-1)
    L = 1 << ((z//SCALE).bit_length())
    while L<=min(high,step):
        if (x+L)//(2*L)!=(x+step+L)//(2*L):
            yield L
        L *= 2
    if high>step:
        yield high


def threshold_starts(by_age,L):
    """Distinct candidates in the 128-point grid, returning their tightest tests.

    by_age contains the nonzero load positions in decreasing order of age
    index, hence newest first. The condition is S >= (r/GRID - 2/SCALE)*L.
    """
    seen = GRID-1
    for j,S in by_age:
        last = min(2*GRID-1, ((S*SCALE+2*L)*GRID)//(SCALE*L))
        if last>seen:
            yield j,S,(last*(SCALE//GRID)-2)*L
            seen = last
            if last==2*GRID-1:
                return


class Few:
    """Deterministic General Min-Sum. Masks refer to nonempty batches."""

    keep = KEEP

    def __init__(self, *, history=False, audit=False):
        self.pools = []
        self.t = self.m = self.Y = self.last_birth = 0
        self.stats = Counter()
        self.history = history
        self.audit = audit
        self.marked = set()
        self.segment = 1
        self.tail = deque(maxlen=self.keep)
        self.repacked = False
        if history:
            self.issues,self.retired,self.snapshots,self.events,self.segments = [],[],[],[],[]

    def _files(self):
        return [f for pool in self.pools for f in pool.all_files()]

    def _parts(self):
        return [(p,pool) for pool in self.pools for f in pool.all_files()
                for p in f.parts if p.token]

    def _rank(self):
        return sum(1+len(pool.files)+len(pool.extras) for pool in self.pools)

    def _finish(self, structural=()):
        """End a stretch of appointments that left file and pool counts unchanged."""
        end = self.stats['issued']
        if self.segment<=end:
            active = {p.number for f in self._files() for p in f.parts if p.number>=self.segment}
            chosen = set(sorted(active)[:2])
            for nums in self.tail:
                chosen.update(nums)
            chosen.update(structural)
            self.marked.update(chosen&active)
            if self.history:
                self.segments.append((self.segment,end,tuple(sorted(active)),
                                      tuple(sorted(chosen)),tuple(structural)))
        self.segment = end+1
        self.tail.clear()
        if not self.history:
            present = {p.number for f in self._files() for p in f.parts}
            self.marked.intersection_update(present)

    def _cancel(self, live, cutoff, price):
        picked = [(p,pool) for p,pool in live if p.token.age>=cutoff]
        holder = max((pool for _,pool in picked),key=lambda pool:pool.end)
        duty = union(p.token.duty for p,_ in picked)
        witness = (1 << (self.m-1))-(1 << cutoff)
        K = sum(p.mass for p,_ in picked)
        assert not duty & ~witness and 9*K>22*price
        self._finish()
        if len(picked)==1:
            assert not self.repacked
            self.stats['singleton'] += 1
        self.repacked = True
        self.stats['hits'] += 1
        self.stats['K'] += K
        self.stats['P'] += price
        for p,_ in picked:
            p.token = None
        for pool in self.pools:
            keep = []
            for f in pool.extras:
                if f.parts[0].token:
                    keep.append(f)
                else:
                    self.stats['discarded'] += f.mass
            pool.extras = keep
        packet = Token(duty,witness,price)
        holder.extras.append(File.make([Part(packet,price,-1,-1,-1,-1)],witness))
        assert len(holder.extras)<=2
        self.stats['twin'] += int(len(holder.extras)==2)
        return K

    def _event(self, base, price, kind):
        if not base:
            return
        self.stats[kind] += 1
        if kind=='handoffs':
            self.stats['H'] += base
        old = self.m-1  # the current newest batch is not eligible
        live = [(p,pool) for p,pool in self._parts() if p.token.age<old]
        by_age = []
        total = 0
        for p,_ in sorted(live,key=lambda item:-item[0].token.age):
            x = p.token
            total += x.mass
            by_age.append((x.age,total))
        if self.history:
            tokens = tuple(p.token for p,_ in live)
        K = 0
        tested = set()
        winner = None
        while True:
            self.stats['rounds'] += 1
            previous = K
            for L in layers(self.Y,base+K):
                if L in tested:
                    continue
                tested.add(L)
                if total*SCALE < (SCALE-2)*L:
                    continue
                for j,S,minimum in threshold_starts(by_age,L):
                    if S<=K:
                        continue
                    if self.repacked and j==by_age[0][0]:
                        continue
                    p = price(j,old)
                    if 22*p*SCALE < 9*minimum:
                        K, winner = S,(j,p)
            if K==previous:
                break
        if winner:
            actual = self._cancel(live,*winner)
            assert K==actual
        if self.history:
            self.events.append((self.t,self.m,self.Y,base,kind,K,
                                tuple(sorted(tested)),tokens,winner))
        self.Y += base+K

    def _materialize(self, front):
        if len(front)==1:
            return front[0]
        parts = [p for f in front for p in f.parts]
        surface = union(p.token.witness for p in parts if p.token)
        self.stats['mixed'] += sum(p.mass for p in parts)
        return File.make(parts,surface)

    def _book(self, now, end, files):
        if not files:
            assert now==end
            return
        files.sort(key=lambda f:f.due)
        a = k = 0
        for f in files:
            if LEAD*(a+f.mass) >= end-max(now,f.due):
                break
            a += f.mass
            k += 1
        assert k<len(files)
        other = files[k]
        d = max(now,other.due)
        if k:
            front = self._materialize(files[:k])
            files = [front]+files[k:]
            if end-LEAD*a <= d:
                wake,targets = end-LEAD*a,(front,)
            else:
                wake = d
                r,q = (front,other) if a<=other.mass else (other,front)
                targets = (q,) if 66*r.mass<23*q.mass else (r,q)
        else:
            wake,targets = d,(other,)
        assert now<=wake<=end and all(f.due<=wake for f in targets)
        self.pools.append(Pool(end,files,wake,targets))

    def _activate(self,tokens,surface,start,files):
        assert tokens and all(not x.duty & ~surface for x in tokens)
        mass = sum(x.mass for x in tokens)
        end = start + SERVICE*mass
        self.stats['W'] += mass
        self.stats['issued'] += 1
        number = self.stats['issued']
        parts = [Part(x,x.mass,end,self.m,start,number) for x in tokens]
        files.append(File.make(parts,surface))
        if self.history:
            self.issues.append((number,self.m,start,end,tuple(tokens)))
        kept = []
        for pool in self.pools:
            if pool.end<=end:
                files.extend(pool.all_files())
            else:
                kept.append(pool)
        self.pools = kept
        return end

    def _jump(self,pool,stop):
        if self.history or len(pool.files)!=1 or pool.extras or pool.wake!=pool.end:
            return False
        f = pool.files[0]
        if any(not p.token for p in f.parts):
            return False
        if any(p.number in self.marked and p.issued<self.m for p in f.parts if p.token):
            return False
        tokens = f.tokens()
        mass = sum(x.mass for x in tokens)
        if not mass:
            return False
        period = SERVICE*mass
        times = (stop-1-pool.end)//period+1
        for other in self.pools:
            if other is not pool:
                times = min(times, (other.wake-1-pool.end)//period+1,
                            (other.end-1-pool.end)//period)
        if times<2:
            return False
        self.pools.remove(pool)
        self.stats['skipped'] += times
        self.stats['handed'] += f.mass + (times-1)*mass
        self.stats['issued'] += times-1
        self.stats['W'] += (times-1)*mass
        files = []
        end = self._activate(tokens,f.surface,pool.end+(times-1)*period,files)
        assert len(files)==1
        self._book(end-period,end,files)
        last = self.stats['issued']
        self.tail.extend((n,) for n in range(last-min(times,self.keep)+1,last+1))
        return True

    def _fire(self,pool,stop,price):
        if self._jump(pool,stop):
            return
        h = sum(p.mass for f in pool.targets for p in f.parts
                if p.token and p.number in self.marked and p.issued<self.m)
        self._event(h,price,'handoffs')
        rank = self._rank()
        stale = any(not p.token for f in pool.targets for p in f.parts)
        begin = self.stats['issued']+1
        self.pools.remove(pool)
        files = list(pool.all_files())
        end = pool.end
        self.stats['pairs'] += int(len(pool.targets)==2)
        for f in pool.targets:
            files.remove(f)
            self.stats['handed'] += f.mass
            tokens = f.tokens()
            if tokens:
                if self.history:
                    self.retired.extend((p,self.m,pool.wake,len(self.events)) for p in f.parts
                                        if p.token and p.due>=0)
                end = self._activate(tokens,f.surface,end,files)
            else:
                self.stats['ghosts'] += 1
        self._book(pool.wake,end,files)
        assigned = tuple(range(begin,self.stats['issued']+1))
        assert self._rank()<=rank
        if self._rank()<rank or stale:
            self.stats['drops'] += int(self._rank()<rank)
            self.stats['stale'] += int(stale)
            self._finish(assigned)
        else:
            self.tail.append(assigned)

    def _verify(self):
        s = self.stats
        files = self._files()
        assert len({p.end for p in self.pools}) == len(self.pools)
        assert s['handed'] + s['discarded'] + sum(f.mass for f in files) == s['W'] + s['P']
        assert 22*s['P']<=9*s['K']<=9*(s['B0']+s['P'])
        used = live = 0
        for f in files:
            assert f.due==max(p.due for p in f.parts)
            for token in f.tokens():
                assert not token.duty & (used | ~f.surface | ~token.witness)
                used |= token.duty
                live += token.mass
        assert live+s['K']==s['B0']+s['P']
        assert used==(1<<self.m)-1 and s['H']<=s['W']
        assert s['hits']<=2*self.m and s['drops']<=4*self.m
        assert s['stale']<=3*self.m and s['handoffs']<=12*(2*self.keep+4)*self.m
        assert s['rounds']<=s['handoffs']+s['expansions']+3*self.m
        assert s['calls']<=2*self.m+29*GRID*s['rounds']

    def _cover(self):
        return tuple(dict.fromkeys(f.surface for f in self._files() if f.surface))

    def advance(self, fresh: bool, price: Callable | None = None):
        def floor(a,b):
            return int(UNITS*amount(price(a,b)))
        return self.advance_floor(fresh, floor if price is not None else None)

    def advance_floor(self, fresh: bool, oracle: Callable | None = None):
        """oracle(a,b) returns floor(256*cost) for nonempty batch ranks [a,b)."""
        if type(fresh) is not bool:
            raise TypeError("fresh must be a boolean")
        now = self.t*TICKS
        cache = {}
        def price(a,b):
            if (a,b) not in cache:
                if oracle is None:
                    raise ValueError("this step needs a current interval oracle")
                assert 0<=a<b<=self.m
                q = oracle(a,b)
                if type(q) is not int or q<0:
                    raise ValueError("expected an unsigned floor quotation")
                cache[a,b] = q+1
            return cache[a,b]
        if fresh:
            self._finish()
            self._event(self.last_birth,price,'expansions')
            self.repacked = False
            self.m += 1
            if self.history:
                self.snapshots.append((self.t,self.Y,len(self.events),
                                       tuple(p.token for p,_ in self._parts())))
            batch = 1 << (self.m-1)
            value,witness = min((price(self.m-1,self.m),batch),
                                (price(0,self.m),2*batch-1))
            self.stats['B0'] += value
            self.last_birth = value
            files = []
            end = self._activate([Token(batch,witness,value)],witness,now,files)
            self._book(now,end,files)
            self._finish((self.stats['issued'],))
        stop = now+TICKS
        best = self._cover()
        while self.pools:
            pool = min(self.pools,key=lambda p:(p.wake,p.end))
            if pool.wake>=stop:
                break
            self._fire(pool,stop,price)
            candidate = self._cover()
            if len(candidate)<len(best):
                best = candidate
        self.stats['calls'] += len(cache)
        self.stats['empty_calls'] += len(cache)*int(not fresh)
        self.stats['peak_calls'] = max(self.stats['peak_calls'],len(cache))
        self.t += 1
        if self.audit:
            self._verify()
        return validate(best,(1<<self.m)-1)


class Measured(Few):
    """The same controller on observations satisfying |z-128*w| <= 1.

    The exact inherited API is also valid. advance_observed accepts the
    lower-precision value directly. Quoted values need not be monotone.
    """

    keep = 20

    def advance_observed(self, fresh: bool, oracle: Callable | None = None):
        def lifted(a,b):
            observation = oracle(a,b)
            if type(observation) is not int or observation<0:
                raise ValueError("expected an unsigned price observation")
            return 2*observation+1
        return super().advance_floor(fresh,lifted if oracle is not None else None)
