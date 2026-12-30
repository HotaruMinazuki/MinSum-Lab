"""Fixed additive weights, virtual interval packing and online point sampling.

Zero records can ride in subsequent physical writes for free. The virtual
and physical algorithms share the same decisions. Only the physical masks
depend on the random representative. Output may contain immutable overlaps.
"""
from dataclasses import dataclass, replace
from fractions import Fraction as Q
from random import Random
from collections import Counter


@dataclass(frozen=True,slots=True)
class Piece:
    idx: int
    mass: Q
    hit: bool


def total(pieces):
    return sum((x.mass for x in pieces),Q(0))


def marked(pieces):
    return sum(1<<x.idx for x in pieces if x.hit)


@dataclass(frozen=True,slots=True)
class File:
    tag: int
    parts: tuple[Piece,...]
    end: Q
    physical: int

    @property
    def mass(self):
        return total(self.parts)


@dataclass(frozen=True,slots=True)
class Pool:
    owner: File
    rest: tuple[File,...]
    due: Q
    chosen: int

    @property
    def files(self):
        return (self.owner,)+self.rest


class Fractional:
    def __init__(self,seed=0):
        self.rng = Random(seed)
        self.stats = Counter()
        self.t = 0
        self.now = Q(0)
        self.pools = []
        self.uid = 0
        self.weights = []
        self.born = []
        self.atoms = []
        self.y = []
        self.cover = frozenset()
        self.init = self.H = self.V = self.S = Q(0)
        self.prepaid = self.extra_time = Q(0)
        self.virtual_reads = self.reads = self.writes = Q(0)
        self.zero = 0
        self.zero_idx = None
        self.separate = self.after = False
        self.good = self.busy = self.good_step = Q(0)

    def new(self,parts,due):
        self.uid += 1
        self.separate = False
        return File(self.uid,tuple(parts),due,marked(parts)|self.zero)

    def choose(self,p):
        return self.rng.randrange(p.denominator)<p.numerator

    def advance_time(self,t):
        if self.separate:
            if self.after:
                self.busy += t-self.now
            else:
                self.good += t-self.now
                self.good_step += t-self.now
        self.now = t

    def split(self,f,take):
        assert 0<take<f.mass
        chosen,left = [],[]
        for x in f.parts:
            if take<=0:
                left.append(x)
            elif take>=x.mass:
                chosen.append(x)
                take -= x.mass
            else:
                p = take/x.mass
                first = x.hit and self.choose(p)
                chosen.append(Piece(x.idx,take,first))
                left.append(Piece(x.idx,x.mass-take,x.hit and not first))
                self.stats["piece_splits"] += 1
                take = Q(0)
        assert take==0
        # The older physical image is immutable, even if its marker moved.
        return chosen,replace(f,parts=tuple(left))

    def arrange(self,owner,others):
        end = owner.end
        if not others:
            return Pool(owner,(),end,owner.tag)
        others.sort(key=lambda f:(f.end,f.tag))
        assert all(self.now<=f.end<=end for f in others)
        parts = []
        mass = Q(0)
        rem = []
        for i,f in enumerate(others):
            need = end-f.end-mass
            if need<=0:
                if not parts:
                    assert f.end==end
                    return Pool(owner,tuple(others),end,f.tag)
                rem = others[i:]
                break
            if not parts and f.mass>=need:
                self.stats["direct"] += 1
                return Pool(owner,tuple(others),f.end,f.tag)
            if f.mass>need:
                copied,left = self.split(f,need)
                parts.extend(copied)
                mass += need
                rem = [left]+others[i+1:]
                self.stats["partial"] += 1
                break
            parts.extend(f.parts)
            mass += f.mass
        due = end-mass
        assert parts and due>=self.now and all(f.end>=due for f in rem)
        self.prepaid += mass
        self.extra_time += due-self.now
        self.stats["packs"] += 1
        packed = self.new(parts,due)
        return Pool(owner,(packed,*rem),due,packed.tag)

    def activate(self,source=None,fresh=None):
        self.after = True
        old_count = sum(len(p.files) for p in self.pools)
        rem = []
        if source is None:
            active = self.new(fresh,self.now)
            v = Q(0)
            self.init += active.mass
        else:
            self.pools.remove(source)
            active, = [f for f in source.files if f.tag==source.chosen]
            assert active.end==self.now
            rem.extend(f for f in source.files if f.tag!=source.chosen)
            v = source.owner.end-self.now
            assert 0<=v<=active.mass
        w = active.mass
        assert w>0
        self.H += w
        self.V += v
        end = self.now+v+w
        owner = replace(active,end=end)
        self.atoms.append((active.parts,self.now+v,end))
        keep = []
        for a in self.pools:
            if a.owner.end<=end:
                rem.extend(a.files)
                self.stats["captures"] += 1
            else:
                keep.append(a)
        self.pools = keep+[self.arrange(owner,rem)]
        assert sum(len(p.files) for p in self.pools)<=old_count+(source is None)
        self.stats["activations"] += 1

    def next(self,batch=()):
        batch = tuple(Q(w) for w in batch)
        if any(w<0 for w in batch):
            raise ValueError("record weights must be nonnegative")
        self.good_step = Q(0)
        if batch:
            n = len(self.weights)
            self.weights.extend(batch)
            self.born.extend([self.t]*len(batch))
            for j,w in enumerate(batch):
                if not w:
                    self.zero |= 1 << (n+j)
                    self.zero_idx = n+j
                    self.separate = True
                    self.after = False
            fresh = tuple(Piece(n+j,w,True) for j,w in enumerate(batch) if w)
            if fresh:
                self.activate(fresh=fresh)
        while self.pools:
            p = min(self.pools,key=lambda p:(p.due,p.owner.tag))
            if p.due>self.t+1:
                break
            assert self.now<=p.due
            self.advance_time(p.due)
            self.activate(source=p)
        self.advance_time(Q(self.t+1))
        files = [f for p in self.pools for f in p.files]
        assert sum(f.mass for f in files)==self.init
        assert all(f.end>self.now and not marked(f.parts)&~f.physical for f in files)
        allparts = [x for f in files for x in f.parts]
        for i,w in enumerate(self.weights):
            assert sum(x.hit for x in allparts if x.idx==i)==int(w>0)
            assert total(x for x in allparts if x.idx==i)==w
        out = frozenset({f.physical for f in files if f.physical} |
                        ({self.zero} if self.separate else set()))
        covered = 0
        for m in out:
            covered |= m
        assert covered==(1 << len(self.weights))-1
        if sum(x.bit_count() for x in out)>len(self.weights):
            self.stats["overlap"] += 1
        self.virtual_reads += len(files)+int(self.separate)
        self.reads += len(out)
        self.writes += sum(w for m in out-self.cover
                           for j,w in enumerate(self.weights) if m>>j&1)
        self.cover = out
        self.audit()
        self.t += 1
        return tuple(sorted(out))

    def audit(self):
        z = [Q(0)]*len(self.weights)
        for parts,start,end in self.atoms:
            duration = min(self.t+1,end)-max(self.t,start)
            if duration>0:
                for x in parts:
                    z[x.idx] += duration*x.mass/(end-start)
        self.S += sum(z)
        if self.good_step>0:
            z[self.zero_idx] += self.good_step
        self.y.append(z)
        paid = [Q(0)]*len(z)
        for b in range(self.t,-1,-1):
            extra = Q(0)
            for i,y in enumerate(self.y[b]):
                paid[i] += y
                extra += max(0,paid[i]-(self.weights[i] if self.born[i]<b else 0))
            assert extra <= self.t+1-b
            self.stats["columns"] += 1
        assert self.H<=self.init+self.S
        assert self.V<=self.H-self.init
        assert self.prepaid+self.extra_time+self.busy<=self.H+self.V
        assert self.reads<=self.virtual_reads<=self.H+self.V+self.extra_time+self.busy+self.good
        assert self.expected_bound<=4*self.H-self.init+self.good
        self.stats["prefixes"] += 1

    @property
    def expected_bound(self):
        return self.init+self.prepaid+self.virtual_reads

    @property
    def cost(self):
        return self.reads+self.writes
