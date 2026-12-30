"""Whole-file scheduler. All proof accounts use rational numbers.

Each call to next(batch) inserts a possibly empty tuple of new item weights.
In dynamic mode call next_row(row) with all item weights, oldest first.
Return a disjoint immutable cover as bit masks, oldest record in the low bit.
"""
from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as Q
from math import ceil


def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask -= b


def union(files):
    m = 0
    for f in files:
        assert not m & f.mask
        m |= f.mask
    return m


@dataclass(frozen=True, slots=True)
class File:
    mask: int
    mass: Q
    end: Q
    packed: int = 0


@dataclass(slots=True)
class Group:
    start: Q
    extension: Q
    stop: Q | None = None
    billed: bool = False
    source: bool = False


@dataclass(frozen=True, slots=True)
class Pool:
    owner: File
    group: File | None
    outside: tuple[File, ...]
    overflow: bool

    @property
    def files(self):
        return (self.owner,) + (() if self.group is None else (self.group,)) + self.outside

    @property
    def due(self):
        if self.group:
            return self.group.end
        if self.outside:
            return self.outside[0].end
        return self.owner.end

    @property
    def solo(self):
        return self.group is None and not self.outside


class Precursor:
    p = Q(23,35)
    t = p * (1+p)
    alpha = 1/p
    ratio = 2 + t + alpha
    epsilon = Q(1,16384)

    def __init__(self,dynamic=False):
        self.dynamic = dynamic
        self.stats = Counter()
        self.pools = []
        self.groups = {}
        self.cover = frozenset()
        self.weights = []
        self.rows = []
        self.shadow = []
        self.actual = []
        self.born = []
        self.service = []
        self.duals = []
        self.step = 0
        self.now = Q(0)
        self.zero_count = 0
        self.hidden = 0
        self.followers = {}
        self.B = self.H = self.S = self.V = Q(0)
        self.N = self.rebate = Q(0)
        self.first = self.repeat = self.extension = Q(0)
        self.reads = self.writes = Q(0)

    def wt(self,mask):
        return sum((self.weights[j] for j in bits(mask)),Q(0))

    def retire(self,files):
        for f in files:
            if f.packed:
                g = self.groups[f.packed]
                assert g.stop is None
                g.stop = self.now

    def charge(self, files):
        # A one-file packing may be charged even though it does not rewrite.
        for f in files:
            current = self.wt(f.mask)
            assert current <= f.mass
            self.rebate += f.mass-current
            if f.packed:
                self.groups[f.packed].billed = True
                self.repeat += f.mass
                self.stats['repeat'] += 1
            else:
                self.first += f.mass

    def activate(self, fresh=None, source=None):
        s = self.now
        rem = []
        if fresh is not None:
            mask, w = fresh
            v = Q(0)
            self.B += w
        else:
            self.pools.remove(source)
            v = source.owner.end - s
            if source.solo:
                taken = [source.owner]
                self.stats['solo'] += 1
            else:
                taken = [source.group] if source.group else []
                if source.overflow:
                    taken.append(source.outside[0])
                    self.stats['overflow'] += 1
                else:
                    self.stats['reuse'] += 1
                rem = [f for f in source.files if f not in taken]
            assert all(f.end == s for f in taken)
            if source.group:
                self.groups[source.group.packed].source = True
            self.retire(taken)
            if len(taken) > 1:
                self.charge(taken)
                self.stats['joined'] += 1
            mask = union(taken)
            M = sum(f.mass for f in taken)
            self.N += M
            w = self.wt(mask)
            if w < M:
                self.stats['lossy_activation'] += 1
            assert v >= 0
            assert v+(source.group.mass if source.group and source.overflow else 0) <= self.alpha*M
        D = w+v
        e = s+D
        assert w > 0
        self.service.append((mask, w, s+v, e))
        self.H += w
        self.V += v
        owner = File(mask,w,e)
        keep = []
        for a in self.pools:
            if a.owner.end <= e:
                rem.extend(a.files)
                self.stats['captured'] += 1
            else:
                keep.append(a)
        self.pools = keep
        rem.sort(key=lambda f:(f.end,f.mask))
        assert all(s <= f.end <= e for f in rem)
        m = Q(0)
        n = 0
        for f in rem:
            if m+f.mass > self.t*D:
                break
            n += 1
            m += f.mass
        group = None
        overflow = bool(rem) and n == 0
        if n:
            part = rem[:n]
            self.retire(part)
            self.charge(part)
            if n > 1:
                self.stats['packed'] += 1
            last = part[-1].end
            f = last
            if m < self.p*D:
                tail = rem[n].end if n < len(rem) else e
                f = max(last, min(tail, e-m))
                overflow = tail < e-m
                if f > last:
                    self.stats['extended'] += 1
            if last == s:
                self.stats['simultaneous'] += 1
            assert m+f-last <= self.t*D
            self.extension += f-last
            gid = len(self.groups)+1
            self.groups[gid] = Group(s,f-last)
            group = File(union(part),m,f,gid)
        self.pools.append(Pool(owner,group,tuple(rem[n:]),overflow))
        self.stats['activations'] += 1

    def batch_solo(self, a, end):
        # Renew consecutive singleton lifetimes without issuing identical files.
        # No other due event or capture can occur inside this run.
        w = self.wt(a.owner.mask)
        times = 1 + (end-self.now)//w
        other = [p.due for p in self.pools if p is not a]
        if other:
            times = min(times, ceil((min(other)-self.now)/w)-1)
        if times < 2:
            return False
        e = self.now + times*w
        self.service.append((a.owner.mask,w,self.now,e))
        self.N += a.owner.mass+(times-1)*w
        self.H += times*w
        self.pools.remove(a)
        self.pools.append(Pool(File(a.owner.mask,w,e),None,(),False))
        self.stats['batched_runs'] += 1
        self.stats['batched_events'] += times
        return True

    def next(self, batch=()):
        if self.dynamic:
            raise ValueError('use next_row in dynamic mode')
        batch = tuple(Q(w) for w in batch)
        assert all(w >= 0 for w in batch)
        t = self.step
        if batch:
            first = len(self.actual)
            self.actual.extend(batch)
            self.weights.extend(batch)
            self.born.extend([t]*len(batch))
            mask = ((1 << len(batch))-1) << first
            free = None
            if not any(batch):
                free = next((f for a in self.pools for f in a.files
                             if not any(self.actual[j] for j in bits(f.mask))),None)
            if free is not None:
                # Newly arriving zeroes can be carried by a purely zero file.
                # Replacing its physical contents at this instant costs zero.
                leader = free.mask & -free.mask
                self.followers[leader] = self.followers.get(leader,0) | mask
                self.hidden |= mask
                self.stats['zero_followers'] += 1
            else:
                if not any(batch):
                    self.zero_count += 1
                    self.weights[first] = self.epsilon / 2**self.zero_count
                self.activate(fresh=(mask,sum(self.weights[first:])))
        return self.finish(t)

    def next_row(self,row):
        if not self.dynamic:
            raise ValueError('use next in fixed mode')
        row = tuple(Q(w) for w in row)
        n = len(self.actual)
        assert all(w >= 0 for w in row) and len(row) >= n
        assert all(x <= y for x,y in zip(row,self.actual))
        self.actual = row
        if len(row) > n:
            self.shadow.extend([Q(0)]*(len(row)-n))
            self.zero_count += 1
            self.shadow[n] = self.epsilon / 2**self.zero_count
            self.born.extend([self.step]*(len(row)-n))
        self.weights = [x+y for x,y in zip(row,self.shadow)]
        if len(row) > n:
            mask = ((1 << len(row))-1)^((1 << n)-1)
            self.activate(fresh=(mask,self.wt(mask)))
        return self.finish(self.step)

    def finish(self,t):
        while self.pools:
            a = min(self.pools,key=lambda a:(a.due,a.owner.mask))
            if a.due > t+1:
                break
            assert self.now <= a.due
            self.now = a.due
            if a.solo and self.batch_solo(a,Q(t+1)):
                continue
            self.activate(source=a)
        self.now = Q(t+1)
        self.step += 1
        files = [f for a in self.pools for f in a.files]
        assert union(files) == ((1 << len(self.actual))-1)^self.hidden
        assert all(f.end > self.now for f in files)
        out = frozenset(f.mask | sum(follow for leader,follow in self.followers.items()
                                     if leader & f.mask) for f in files)
        self.reads += len(out)
        self.writes += sum(self.actual[j] for mask in out-self.cover for j in bits(mask))
        self.cover = out
        self.rows.append(tuple(self.weights))
        self.audit(t)
        return tuple(sorted(out))

    @property
    def cost(self):
        return self.reads+self.writes

    def audit(self,t):
        y = [Q(0)]*len(self.weights)
        for mask,w,start,end in self.service:
            length = min(end,t+1)-max(start,t)
            if length > 0:
                if self.wt(mask)<w:
                    self.stats['lossy_service'] += 1
                for j in bits(mask):
                    y[j] += length*self.weights[j]/w
        self.S += sum(y)
        self.duals.append(y)
        paid = [Q(0)]*len(y)
        for b in range(t,-1,-1):
            extra = Q(0)
            for j,rate in enumerate(self.duals[b]):
                paid[j] += rate
                extra += max(0,paid[j]-(self.rows[b][j] if self.born[j]<b else 0))
            assert extra <= t+1-b
            self.stats['columns'] += 1
        assert self.H <= self.B+self.S
        assert self.first <= self.H and self.N <= self.H
        assert self.writes <= self.B+self.first+self.repeat-self.rebate
        extra = sum((g.extension if g.billed and not g.source else
                     ((self.now if g.stop is None else g.stop)-g.start)
                     for g in self.groups.values()),Q(0))
        assert self.reads <= self.S+self.V+extra+self.rebate+(self.H-self.first)
        assert self.V+extra+self.repeat <= self.t*self.H+self.alpha*self.N
        if not self.dynamic:
            assert self.reads <= self.S+self.V+self.extension
            assert self.V+self.extension+self.repeat <= self.t*self.H+self.alpha*(self.H-self.B)
            assert self.cost <= self.ratio*(self.B+self.S)-self.alpha*self.B
        assert self.cost <= self.ratio*(self.B+self.S)
        assert self.ratio*(1+self.epsilon) < Q(83,18)
        self.stats['prefixes'] += 1


def run(batches):
    a = Precursor()
    path = [a.next(batch) for batch in batches]
    return a,path


def run_rows(rows):
    a = Precursor(dynamic=True)
    return a,[a.next_row(row) for row in rows]
