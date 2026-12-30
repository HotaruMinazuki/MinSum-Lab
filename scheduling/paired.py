"""Matched inheritance in deadline pools. Rational reference and proof meters.

Call next(row) once per unit step. A row contains all version weights so far,
including expired versions. Birth order is fixed. Old weights may not rise.
Every emitted mask denotes an immutable physical component.
"""
from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as Q


def members(mask):
    while mask:
        b = mask & -mask
        yield b
        mask ^= b


def combine(masks):
    out = 0
    for m in masks:
        assert not out & m
        out |= m
    return out


@dataclass(frozen=True, slots=True)
class Atom:
    seq: int
    mask: int
    tag: int
    left: int
    w: Q
    born: Q
    wait: Q
    old: Q

    @property
    def pay(self):
        return self.born+self.wait

    @property
    def duration(self):
        return self.w+self.wait

    @property
    def end(self):
        return self.born+self.duration


@dataclass(frozen=True, slots=True)
class Block:
    base: tuple[Atom, ...]
    prefix: tuple[Atom, ...]
    physical: int
    logical: int
    nominal: Q

    @classmethod
    def make(cls, base, prefix=(), physical=None):
        core = base+prefix
        m = combine(a.mask for a in core)
        assert all(a.end <= base[0].end for a in core)
        assert len(base) == 1 or (len(base) == 2 and base[1].end == base[0].pay)
        return cls(base, prefix, m if physical is None else physical, m,
                   sum((a.w for a in core), Q(0)))

    @property
    def end(self):
        return self.base[0].end

    @property
    def atoms(self):
        return self.base+self.prefix


@dataclass(frozen=True, slots=True)
class Pool:
    primary: Block
    external: tuple[Block, ...]

    @property
    def trigger(self):
        return self.external[0].end if self.external else self.primary.end

    @property
    def files(self):
        return (self.primary,)+self.external


class Paired:
    def __init__(self, static=False, h=None, k=None, alternating=False, q=Q(147,172)):
        self.static = static
        self.alternating = alternating
        self.marked = set()
        if alternating:
            if static or h is not None or k is not None:
                raise ValueError("alternation uses the same rule on both models")
            self.q = Q(q)
            self.p = 2*self.q-1
            assert 0 < self.p < self.q < 1
            assert self.q*self.q/(1+self.q) + self.p*self.q >= 1
            h = 1/self.p
        self.h = Q(h) if h is not None else (Q(5,4) if static else Q(8,7))
        h = self.h
        self.k = Q(k) if k is not None else ((2*h+1)/(h+1) if static else Q(3,2))
        k = self.k
        assert h >= 1 and 1 < k <= 2
        if static:
            assert k >= (2*h+1)/(h+1)
            self.c = 3+h+1/h-h/k+h/(h+1)
        else:
            self.c = 3+h+1/h-h*(1-1/k-(k-1)/(h+1))
        if alternating:
            self.c = 3+2*self.q
        self.now = Q(0)
        self.tick = 0
        self.row = ()
        self.rows = []
        self.birth = {}
        self.born_step = {}
        self.pools = []
        self.events = []
        self.y = []
        self.free = 0
        self.tag = 0
        self.guard = []
        self.cover = frozenset()
        self.sources, self.selected, self.packed = set(), set(), set()
        self.charged_bases = set()
        self.H = self.V = self.U = self.G = self.Vs = self.J = Q(0)
        self.S = self.B0 = self.Z = self.reads = self.writes = Q(0)
        self.inherited = self.prefix = self.parts = self.repeat = Q(0)
        self.slot_bonus = self.used = Q(0)
        self.stats = Counter()

    def wt(self, mask):
        return sum((self.row[b.bit_length()-1] for b in members(mask)), Q(0))

    def files(self):
        return [f for p in self.pools for f in p.files]

    def threshold(self,a):
        if self.alternating:
            return a.duration*(self.q if a in self.marked else self.p)
        return a.duration/self.h

    def pack(self, base, inherited, available):
        a = base[0]
        available.sort(key=lambda f: (f.end, f.logical))
        z = Q(0)
        prefix = []
        assert all(self.now < f.end <= a.end for f in available)
        for f in available:
            if z + f.nominal >= self.threshold(a):
                break
            z += f.nominal
            prefix.append(f)
            holder = f.base[0]
            assert holder not in self.selected and holder not in self.packed
            self.packed.add(holder)
            self.slot_bonus += f.end-self.now
            assert not self.charged_bases.intersection(f.base)
            self.charged_bases.update(f.base)
            self.parts += sum(self.wt(q.mask) for q in f.base)
            if f.prefix:
                assert holder not in self.sources
                self.repeat += sum(self.wt(q.mask) for q in f.prefix)
                self.stats['repeated_pack'] += 1
            self.stats['pack'] += 1
        self.inherited += inherited
        self.prefix += sum(self.wt(f.logical) for f in prefix)
        block = Block.make(base, tuple(q for f in prefix for q in f.atoms))
        assert self.wt(block.physical) <= a.w+inherited+z
        return Pool(block, tuple(available[len(prefix):]))

    def activate(self, fresh=0):
        before = len(self.files())+bool(self.free)
        released, remaining, residual = [], [], []
        for p in self.pools:
            if p.trigger > self.now:
                remaining.append(p)
                continue
            if p.primary.end <= self.now:
                released.extend(a for f in p.files for a in f.atoms)
                continue
            ripe = [f for f in p.external if f.end <= self.now]
            unfinished = [f for f in p.external if f.end > self.now]
            assert ripe
            group = p.primary.prefix+tuple(a for f in ripe for a in f.atoms)
            assert sum(a.w for a in group) >= self.threshold(p.primary.base[0])
            released.extend(group)
            old = Block.make(p.primary.base, physical=p.primary.physical)
            residual.append((old, unfinished))
            self.stats['early'] += 1
        assert fresh or released
        assert not fresh or not released
        assert all(a.end <= self.now for a in released)
        m = sum((a.w for a in released), Q(0))
        self.used += m
        current = combine([fresh]+[a.mask for a in released])
        w = self.wt(current)
        if not fresh:
            assert w <= m
        source = max((b for b, _ in residual), key=lambda f:(f.end, f.logical), default=None)
        v = source.end-self.now if source else Q(0)
        assert 0 <= v <= self.h*m
        if self.static:
            assert v <= self.h*w
        self.pools = remaining
        if not v and not w:
            if not self.free:
                self.tag = fresh & -fresh if fresh else released[0].tag
                assert self.tag & current and self.wt(self.tag) == 0
                assert all(not a.w or a.seq < self.birth[self.tag] or a.end <= self.now
                           for a in self.events)
                self.guard.append([self.tag,self.now,None])
                self.stats['guard'] += 1
            self.free = combine((self.free,current))
        else:
            if self.free:
                self.guard[-1][2] = self.now
                current = combine((current,self.free))
                self.free = self.tag = 0
            self.tick += 1
            if w:
                positive = [b for b in members(current) if self.wt(b)]
                tag = min(positive)
                left = min(self.birth[b] for b in positive)
            else:
                # Early handoff with no live weight. A real positive
                # predecessor exists because m >= v/h > 0.
                tag = next(q.tag for q in released if q.w)
                left = self.birth[tag]
                self.stats['zero_wait'] += 1
            a = Atom(self.tick,current,tag,left,w,self.now,v,m)
            for old in self.events:
                if w and old.w and left <= old.seq:
                    assert old.end <= a.pay, (old,a)
                if old.mask & current:
                    assert old.end <= self.now
            self.events.append(a)
            self.H += w
            self.V += v
            self.stats['activations'] += 1
            adopted = []
            selected = None
            base = (a,)
            fee = Q(0)
            if source:
                u = source.base[0]
                assert u not in self.sources and u not in self.packed
                self.sources.add(u)
                self.U += u.w
                self.Vs += u.wait
                if len(source.base) == 1 and (self.alternating or v >= self.k*u.w):
                    self.selected.add(u)
                    self.marked.add(a)
                    self.G += v-u.w
                    self.J += v
                    fee = u.w
                    selected = source
                    base = (a,u)
                    self.stats['selected'] += 1
                if len(source.base) == 2:
                    self.stats['blocked'] += 1
            for old, others in residual:
                if old is not selected:
                    adopted.append(old)
                adopted.extend(others)
            keep = []
            for p in remaining:
                if p.primary.end <= a.end:
                    adopted.extend(p.files)
                else:
                    keep.append(p)
            keep.append(self.pack(base, fee, adopted))
            self.pools = keep
        if not fresh:
            assert len(self.files()) + bool(self.free) <= before
        self._state()

    def _state(self):
        files = self.files()
        target = (1<<len(self.row))-1
        assert combine([self.free]+[f.logical for f in files]) == target
        assert all(f.logical & f.physical == f.logical for f in files)
        assert all(f.end > self.now and self.wt(f.logical) <= f.nominal for f in files)
        assert all(p.trigger > self.now for p in self.pools)
        assert all(p.primary.end >= f.end for p in self.pools for f in p.files)
        assert self.H == self.used + sum(f.nominal for f in files)

    def next(self,row):
        t = len(self.rows)
        assert self.now == t
        row = tuple(Q(v) for v in row)
        old = len(self.row)
        if len(row)<old or min(row,default=0)<0 or any(u<v for u,v in zip(self.row,row)):
            raise ValueError("only nonnegative monotonically declining weights are supported")
        if self.static and self.row != row[:old]:
            raise ValueError("the static rule cannot be used with declining weights")
        self.tick += 1
        fresh = (1<<len(row))-(1<<old)
        for b in members(fresh):
            self.birth[b] = self.tick
            self.born_step[b] = t
        self.row = row
        self.rows.append(row)
        self.B0 += self.wt(fresh)
        if fresh:
            self.activate(fresh)
        while self.pools:
            finish = min(p.trigger for p in self.pools)
            if finish > t+1:
                break
            assert self.now < finish
            self.now = finish
            self.activate()
        self.now = Q(t+1)
        self._state()
        files = self.files()
        masks = {f.physical for f in files}
        if self.free:
            masks.add(self.free)
        if sum(m.bit_count() for m in masks) > len(row):
            self.stats['overlap'] += 1
        self.writes += sum(self.wt(m) for m in masks-self.cover)
        self.reads += len(masks)
        self.cover = frozenset(masks)
        self._cert(t)
        return tuple(sorted(masks))

    def _cert(self,t):
        y = [Q(0)]*len(self.row)
        for a in self.events:
            length = min(a.end,t+1) - max(a.pay,t)
            if length > 0:
                assert a.w > 0
                for b in members(a.mask):
                    j = b.bit_length()-1
                    y[j] += length*self.row[j]/a.w
        self.S += sum(y)
        for tag, born, until in self.guard:
            length = max(Q(0),min(t+1,until if until is not None else self.now)-max(t,born))
            self.Z += length
            y[tag.bit_length()-1] += length
        self.y.append(y)
        paid = [Q(0)]*len(self.row)
        for start in range(t,-1,-1):
            excess = Q(0)
            for j,w in enumerate(self.rows[start]):
                paid[j] += self.y[start][j]
                excess += max(Q(0),paid[j]-(w if self.born_step[1<<j] < start else 0))
            assert excess <= t+1-start
            self.stats['columns'] += 1
        H,V,U,G,h,k = self.H,self.V,self.U,self.G,self.h,self.k
        E = self.B0+self.S-H
        assert E >= 0 and self.used <= H and V <= h*H and U+self.Vs <= h*H
        assert self.prefix == self.parts+self.repeat
        assert self.parts <= self.S+self.slot_bonus
        assert self.writes <= H+self.inherited+self.prefix
        assert self.reads <= H+V-self.J-self.slot_bonus+self.Z
        assert G == self.J-self.inherited
        if self.alternating:
            self._alternating_bound(E)
        else:
            assert self.repeat <= (H-U+V-self.Vs)/h
            assert self.prefix <= (H+V)/h
        if self.static:
            assert V <= k*(U+G)
            assert U <= (2*h*H-V)/(h+1)
            assert self.cost <= self.c*H+self.Z
        elif not self.alternating:
            assert V <= k*U+k/(k-1)*G
            assert self.S <= H-(V-self.Vs)/h+H-U+E
            assert self.cost <= 3*H+V+(1+1/h)*(H-U)-G+E+self.Z
        if not self.alternating:
            assert self.cost <= (2+1/h)*H+(1+1/h)*V-G+self.Z
        assert self.cost <= self.c*(self.B0+self.S+self.Z)
        self.stats['prefixes'] += 1

    def _alternating_bound(self,E):
        p,q = self.p,self.q
        groups = [[],[],[],[]]
        for a in self.events:
            index = (2 if a in self.marked else 0)+(0 if a in self.sources else 1)
            groups[index].append(a)
        w,v,loss = ([sum((fn(a) for a in g),Q(0)) for g in groups]
                    for fn in [lambda a:a.w,lambda a:a.wait,lambda a:max(Q(0),a.old-a.w)])
        n,f,e,t = range(4)
        D = [w[i]+v[i] for i in range(4)]
        assert self.sources-self.marked == self.selected
        assert self.inherited == w[n] and self.J == v[e]+v[t]
        assert self.repeat <= p*D[f]+q*D[t]
        assert self.S + sum(loss) <= self.H+E
        assert v[n]+v[f] <= D[e] and v[e]+v[t] <= D[n]
        assert q*v[f] <= w[f]+loss[f] and q*v[n] <= w[n]+loss[n]
        assert p*D[n] <= w[e]+w[t]+loss[e]+loss[t]
        assert D[n] <= q*(w[n]+w[e]+w[t])+sum(loss)-loss[f]
        tail = v[n]+v[f]+w[n]+p*D[f]+q*D[t]
        assert tail <= 2*q*self.H+sum(loss)
        assert self.cost <= self.c*self.H+E+self.Z

    @property
    def cost(self):
        return self.reads+self.writes


def run(rows,**options):
    alg = Paired(**options)
    paths = [alg.next(row) for row in rows]
    return alg,paths
