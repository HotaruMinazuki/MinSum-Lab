"""Randomized whole-file scheduling for fixed and nonincreasing weights.

Only the physical bit masks depend on the random bits.  Every virtual
decision, service interval, and coefficient is deterministic.  A fractional
virtual transfer takes a whole physical file with that same probability.
"""
from dataclasses import dataclass, replace
from collections import Counter
from fractions import Fraction as Q
from random import Random


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask -= bit


@dataclass(slots=True)
class Atom:
    pieces: tuple
    weight: Q
    begin: Q
    end: Q
    served: Q = Q(0)


@dataclass(frozen=True, slots=True)
class File:
    tag: int
    mass: Q
    end: Q
    slices: tuple
    mask: int
    principal: bool


@dataclass(frozen=True, slots=True)
class Pool:
    owner: File
    rest: tuple
    due: Q
    chosen: int
    packed: bool

    @property
    def files(self):
        return (self.owner,)+self.rest


class Bernoulli:
    def __init__(self,seed=0):
        self.rng = Random(seed)
        self.stats = Counter()
        self.tag = self.t = 0
        self.now = Q(0)
        self.weights = ()
        self.rows = []
        self.born = []
        self.atoms = []
        self.pools = []
        self.duals = []
        self.cover = frozenset()
        self.pending = 0
        self.pending_idx = None
        self.after = False
        self.horizon = Q(0)
        self.H = self.B0 = self.V = self.S = self.E = self.N = Q(0)
        self.bridge = self.good = self.busy = self.zero_wait = Q(0)
        self.no_pack = self.direct_wait = self.direct_mass = Q(0)
        self.virtual_packing = self.pack_writes = self.pack_reads = Q(0)
        self.early = self.max_reads = self.max_writes = Q(0)
        self.reads = self.writes = self.materialized = self.integral = Q(0)

    def choose(self,p):
        return self.rng.randrange(p.denominator)<p.numerator

    def files(self):
        return [f for p in self.pools for f in p.files]

    def physical(self):
        masks = [f.mask for f in self.files() if f.mask]
        if self.pending:
            masks.append(self.pending)
        seen = 0
        for m in masks:
            assert not seen&m
            seen |= m
        assert seen==(1<<len(self.weights))-1
        return frozenset(masks)

    def actual(self,m):
        return sum((self.weights[i] for i in bits(m)),Q(0))

    def price(self,pieces):
        return sum((self.weights[i]*p for i,p in pieces),Q(0))

    def flatten(self,slices):
        parts = Counter()
        for k,r in slices:
            for i,q in self.atoms[k].pieces:
                parts[i] += r*q
        return tuple(sorted(parts.items()))

    def materialize(self,m):
        assert self.actual(self.pending)==0
        self.materialized += self.actual(m)
        m |= self.pending
        self.pending = 0
        self.pending_idx = None
        return m

    def archive(self,idx,m,v):
        assert self.actual(m)==0 and self.weights[idx]==0
        self.pending |= m
        self.pending_idx = idx
        self.horizon = self.now+v
        self.after = False
        self.zero_wait += v
        self.stats['archive'] += 1

    def advance(self,t):
        s = self.now
        assert t>=s
        if t==s:
            return
        self.integral += (t-s)*len(self.physical())
        slots = Q(self.pending_idx is not None)
        for f in self.files():
            assert t<=f.end
            slots += f.slices[0][1] if f.principal else 1
        self.max_reads += (t-s)*slots
        if self.pending_idx is not None:
            transient = max(0,min(t,self.horizon)-s)
            self.bridge += transient
            if self.after:
                self.busy += t-s-transient
            else:
                self.good += t-s-transient
                self.duals[-1][self.pending_idx] += t-s-transient
        for h in self.atoms:
            duration = min(t,h.end)-max(s,h.begin)
            if duration<=0:
                continue
            for i,r in h.pieces:
                y = duration*r*self.weights[i]/h.weight
                h.served += y
                self.duals[-1][i] += y
                self.S += y
        self.now = t

    def portion(self,f,m):
        # Select a fraction of *every* virtual slice using a single coin.
        assert 0<m<=f.mass
        p = m/f.mass
        move = p==1 or self.choose(p)
        if f.principal:
            assert len(f.slices)==1
            self.early += f.slices[0][1]*p*(f.end-self.now)
        taken = tuple((k,r*p) for k,r in f.slices)
        leftover = None
        if p<1:
            self.stats['splits'] += 1
            leftover = replace(f,mass=f.mass-m,mask=0 if move else f.mask,
                               slices=tuple((k,r*(1-p)) for k,r in f.slices))
        return taken,(f.mask if move else 0),leftover

    def arrange(self,owner,other):
        e = owner.end
        assert self.now<=e and all(self.now<=f.end<=e for f in other)
        other.sort(key=lambda f:(f.end,f.tag))
        if not other or other[0].mass>=e-other[0].end:
            choice = other[0] if other else owner
            self.no_pack += e-self.now
            self.stats['direct'] += 1
            return Pool(owner,tuple(other),choice.end,choice.tag,False)
        mass = Q(0)
        slices = Counter()
        physical = 0
        remaining = []
        for i,f in enumerate(other):
            need = e-f.end-mass
            if need<=0:
                remaining = other[i:]
                break
            amount = min(need,f.mass)
            take,selected,tail = self.portion(f,amount)
            physical |= selected
            mass += amount
            for k,r in take:
                slices[k] += r
            if tail is not None:
                remaining = [tail]+other[i+1:]
                break
        due = e-mass
        assert mass>0 and due>=self.now and all(f.end>=due for f in remaining)
        parts = tuple(sorted(slices.items()))
        self.virtual_packing += mass
        self.pack_writes += self.price(self.flatten(parts))
        self.pack_reads += due-self.now
        self.tag += 1
        f = File(self.tag,mass,due,parts,self.materialize(physical),False)
        self.stats['packs'] += 1
        return Pool(owner,(f,*remaining),due,f.tag,True)

    def activate(self,source=None,batch=None):
        rem = []
        self.stats['events'] += 1
        if source is None:
            pieces = tuple((i,Q(1)) for i in bits(batch))
            mask = batch
            v = Q(0)
            w = self.price(pieces)
            self.B0 += w
            if w==0:
                self.archive(pieces[0][0],mask,v)
                return
            mask = self.materialize(mask)
        else:
            self.pools.remove(source)
            f, = [f for f in source.files if f.tag==source.chosen]
            assert f.end==self.now
            rem = [h for h in source.files if h.tag!=source.chosen]
            v = source.owner.end-self.now
            assert 0<=v<=f.mass
            self.N += f.mass
            self.V += v
            if not source.packed:
                self.direct_mass += f.mass
                self.direct_wait += v
            pieces = self.flatten(f.slices)
            mask = f.mask
            w = self.price(pieces)
            assert all(self.atoms[k].end<=self.now for k,_ in f.slices)
            receipt = sum(r*self.atoms[k].served for k,r in f.slices)
            assert w<=receipt<=f.mass
            self.E += receipt-w
            if w==0:
                self.archive(pieces[0][0],mask,v)
                self.stats['zero_reset'] += 1
                if rem:
                    anchor = max(rem,key=lambda h:h.end)
                    assert anchor.end==source.owner.end
                    rem.remove(anchor)
                    self.pools.append(self.arrange(anchor,rem))
                else:
                    assert not v
                return
        self.after = True
        e = self.now+v+w
        self.H += w
        self.atoms.append(Atom(pieces,w,self.now+v,e))
        self.tag += 1
        owner = File(self.tag,w,e,((len(self.atoms)-1,Q(1)),),mask,True)
        keep = []
        for p in self.pools:
            if p.owner.end<=e:
                rem.extend(p.files)
                self.stats['captured'] += 1
            else:
                keep.append(p)
        self.pools = keep+[self.arrange(owner,rem)]

    def next(self,batch=()):
        return self.next_row(self.weights+tuple(batch))

    def next_row(self,row):
        row = tuple(map(Q,row))
        n = len(self.weights)
        if (len(row)<n or any(w<0 for w in row) or
                any(w>v for w,v in zip(row,self.weights))):
            raise ValueError('weights must be nonnegative and nonincreasing')
        self.weights = row
        self.rows.append(row)
        self.duals.append([Q(0)]*len(row))
        self.born.extend([self.t]*(len(row)-n))
        if len(row)>n:
            self.activate(batch=(1<<len(row))-(1<<n))
        while self.pools:
            p = min(self.pools,key=lambda x:(x.due,x.owner.tag))
            if p.due>self.t+1:
                break
            self.advance(p.due)
            old = len(self.physical())
            self.activate(source=p)
            assert len(self.physical())<=old
        self.advance(Q(self.t+1))
        out = self.physical()
        self.reads += len(out)
        self.writes += sum(self.actual(m) for m in out-self.cover)
        self.cover = out
        self.audit()
        self.t += 1
        return tuple(sorted(out))

    @property
    def cost(self):
        return self.reads+self.writes

    @property
    def expected_bound(self):
        return self.max_reads+self.B0+self.pack_writes

    def audit(self):
        assert self.reads<=self.integral
        assert self.writes<=self.materialized
        assert self.N+sum(f.mass for f in self.files())==self.H
        assert self.H+self.E<=self.B0+self.S
        assert self.V<=self.N
        assert self.bridge<=self.zero_wait
        assert self.busy+self.direct_wait<=self.no_pack
        assert self.virtual_packing+self.pack_reads+self.no_pack==self.H+self.V
        missing = self.B0+self.N-self.H-self.E
        assert 0<=missing<=self.direct_mass+self.early+self.virtual_packing-self.pack_writes
        assert self.max_reads<=self.H+self.V-self.zero_wait-self.early+self.pack_reads+(
            self.good+self.bridge+self.busy)
        assert self.expected_bound<=4*self.H+self.E-(self.H-self.N)+self.good
        assert self.expected_bound<=4*(self.B0+self.S+self.good)
        paid = [Q(0)]*len(self.weights)
        for u in range(self.t,-1,-1):
            extra = Q(0)
            for j,y in enumerate(self.duals[u]):
                paid[j] += y
                extra += max(0,paid[j]-(self.rows[u][j] if self.born[j]<u else 0))
            assert extra<=self.t+1-u
            self.stats['columns'] += 1
        self.stats['prefixes'] += 1
