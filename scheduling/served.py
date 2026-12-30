"""Whole-file compaction, with a service reservation for completed units only.

No record data is split. Each service unit belongs to a single whole physical
file. The explicit rational implementation retains all history for an audit.
"""
from dataclasses import dataclass, replace
from fractions import Fraction as Q
from collections import Counter
from precursor import bits, union


@dataclass(frozen=True,slots=True)
class Unit:
    item: int
    start: Q
    end: Q

    @property
    def mass(self):
        return self.end-self.start

    def left(self,u):
        return max(0,self.end-max(u,self.start))


@dataclass(frozen=True,slots=True)
class File:
    mask: int
    units: tuple
    end: Q

    @property
    def mass(self):
        return sum((x.mass for x in self.units),Q(0))

    def incomplete(self,u):
        return sum((x.left(u) for x in self.units),Q(0))

    def reserve(self,s):
        assert s<=self.end and all(x.end<=self.end for x in self.units)
        ticks = {s,self.end}
        ticks.update(t for x in self.units for t in (x.start,x.end) if t>=s)
        return max(t-s+self.incomplete(t) for t in ticks)


@dataclass(slots=True)
class Pool:
    anchor: File
    rest: list
    wake: Q
    mode: str
    chosen: tuple
    held: Q = Q(0)
    origin: Q = Q(0)

    @property
    def files(self):
        return [self.anchor,*self.rest]

    @property
    def cap(self):
        return self.anchor.end

    def reserve(self,s):
        if self.mode.startswith('hold_'):
            p,b = self.rest[:2]
            stored = self.held-2*(s-self.origin)
            assert stored>=p.reserve(s)+b.reserve(s)
            return stored+sum(f.reserve(s) for f in [self.anchor,*self.rest[2:]])
        return self.held+sum(f.reserve(s) for f in self.files)


def pieces(files):
    return tuple(x for f in files for x in f.units)


def split_paid(units,s):
    done,waiting = [],[]
    for x in units:
        if x.start<s:
            done.append(Unit(x.item,x.start,min(x.end,s)))
        if x.end>s:
            waiting.append(Unit(x.item,max(x.start,s),x.end))
    return done,waiting


class Served:
    def __init__(self):
        self.weights = []
        self.born = []
        self.pools = []
        self.history = []
        self.duals = []
        self.stats = Counter()
        self.traces = []
        self.now = Q(0)
        self.t = self.pending = 0
        self.after = False
        self.limit = Q(0)
        self.cover = frozenset()
        self.B0 = self.H = self.S = self.G = self.J = self.free = Q(0)
        self.reads = self.writes = self.built = self.area = Q(0)

    def wt(self,mask):
        return sum((self.weights[i] for i in bits(mask)),Q(0))

    def physical(self):
        files = [f for p in self.pools for f in p.files]
        seen = union(files)
        assert not seen&self.pending
        assert (seen|self.pending)==(1<<len(self.weights))-1
        assert all(f.mass==self.wt(f.mask)>0 for f in files)
        assert all(p.wake<=f.end<=p.cap for p in self.pools for f in p.files)
        return frozenset([f.mask for f in files]+([self.pending] if self.pending else []))

    def materialize(self,mask):
        # A singleton prepack is still materialized if it must carry zeroes.
        self.built += self.wt(mask)
        mask |= self.pending
        self.pending = 0
        return mask

    def issue(self,units,begin,why):
        plan = []
        for x in units:
            assert x.end<=self.now
            z = Unit(x.item,begin,begin+x.mass)
            plan.append(z)
            begin = z.end
            self.H += x.mass
        if plan:
            self.stats['positive'] += 1
            self.history.append((self.now,why,tuple(plan)))
        return tuple(plan)

    def absorb(self,e):
        rest,keep = [],[]
        for p in self.pools:
            if p.cap<=e:
                rest.extend(p.files)
                self.stats['swallowed_'+p.mode] += 1
            else:
                keep.append(p)
        self.pools = keep
        return rest

    def earliest(self):
        return min(self.pools,key=lambda p:(p.wake,-p.cap,p.anchor.mask),default=None)

    def cut(self,rem,e):
        p = Q(0)
        for i,f in enumerate(rem):
            if p and p>=e-f.end:
                return e-p,i,None
            if p+f.mass>=e-f.end:
                return f.end,i,f
            p += f.mass
        return e-p,len(rem),None

    def pack(self,head,f):
        assert head and all(h.end<=f for h in head)
        if len(head)>1:
            self.stats['packs'] += 1
        return File(self.materialize(union(head)),pieces(head),f)

    def unspent(self,D):
        self.free += D
        self.limit = self.now+D

    def arrange(self,owner,rem):
        s,e = self.now,owner.end
        D = e-s
        rem.extend(self.absorb(e))
        rem.sort(key=lambda f:(f.end,f.mask))
        assert D>0 and all(s<=f.end<=e for f in rem)
        f,j,b = self.cut(rem,e)
        assert s<=f<=e
        outer = self.earliest()
        if outer and outer.wake<f:
            h = outer.wake
            j = sum(g.end<=h for g in rem)
            earlier = rem[:j]
            assert sum(g.mass for g in earlier)<e-h
            if earlier:
                outer.rest.append(self.pack(earlier,h))
                self.stats['park_pack'] += 1
            else:
                self.unspent(D)
            outer.rest.extend([owner,*rem[j:]])
            self.stats['park'] += 1
            return
        if not rem:
            self.unspent(D)
            self.pools.append(Pool(owner,[],e,'solo',(owner,)))
            self.stats['solo'] += 1
            return
        v = e-f
        l = f-s
        head = rem[:j]
        p = sum((h.mass for h in head),Q(0))
        if b is None:
            assert v==p>0
            whole = self.pack(head,f)
            self.pools.append(Pool(owner,[whole,*rem[j:]],f,'gap',(whole,)))
            self.stats['gap'] += 1
            return
        assert b.end==f and (p<v or (p==v==0))
        tail = rem[j+1:]
        if b.mass>=v:
            if head:
                tail.append(self.pack(head,f))
            else:
                self.unspent(D)
            self.pools.append(Pool(owner,[b,*tail],f,'direct',(b,)))
            self.stats['direct'] += 1
            return
        group = [*head,b]
        m = p+b.mass
        assert 0<p<v<=m<2*v
        old = sum(g.reserve(s) for g in group)
        if m<=D:
            whole = self.pack(group,f)
            assert whole.reserve(s)<=old
            self.pools.append(Pool(owner,[whole,*tail],f,'whole',(whole,)))
            self.stats['whole'] += 1
            return
        done,waiting = split_paid(pieces(group),s)
        U = sum((x.mass for x in waiting),Q(0))
        c = m-U
        assert 0<=c and U<=old and l<m-v
        if 3*c<m:
            packed = self.pack(head,f)
            targets = (packed,) if p>=b.mass else (packed,b)
            mode = 'hold_one' if p>=b.mass else 'hold_two'
            credit = D+old-p
            assert old-l>=v-max(p,b.mass)
            z = Pool(owner,[packed,b,*tail],f,mode,targets,credit,s)
            self.stats[mode] += 1
        else:
            # The new service contains exactly the units already completed.
            scheduled = self.issue(done,e,'early')
            active = File(self.materialize(union(group)),tuple(waiting)+scheduled,e+c)
            assert active.reserve(s)<=D+c+old
            tail.extend(self.absorb(e+c))
            assert all(f<=g.end<=e+c for g in tail)
            z = Pool(active,[owner,*tail],f,'early',(active,),3*c-m,s)
            self.stats['early'] += 1
            self.stats['partial_early'] += int(U>0)
            self.stats['split_unit'] += int(len(scheduled)+len(waiting)>len(pieces(group)))
        self.pools.append(z)
        self.traces.append(tuple(map(str,(s,z.mode,f,D,p,b.mass,c,U,z.held))))

    def potential(self):
        return sum((p.reserve(self.now) for p in self.pools),Q(0))

    def event(self,source=None,batch=0):
        before = self.potential()
        h,w,free = self.H,self.built,self.free
        self.after = True
        if source is None:
            mass = self.wt(batch)
            self.B0 += mass
            seed = [Unit(i,self.now-self.weights[i],self.now)
                    for i in bits(batch) if self.weights[i]]
            units = self.issue(seed,self.now,'birth')
            owner = File(self.materialize(batch),units,self.now+mass)
            rest = []
        else:
            assert source.wake==self.now
            self.pools.remove(source)
            chosen = source.chosen
            self.stats['fired_'+source.mode] += 1
            mask = union(chosen)
            rest = [h for h in source.files if not (h.mask&mask)]
            start = source.cap
            if source.mode=='early':
                done,waiting = split_paid(source.anchor.units,self.now)
                late = self.issue(done,start,'late')
                if late:
                    self.stats['completed_late'] += 1
                units = tuple(waiting)+late
                owner = File(mask,units,start+sum(x.mass for x in late))
            else:
                assert all(h.end==self.now for h in chosen)
                if len(chosen)>1:
                    mask = self.materialize(mask)
                units = self.issue(pieces(chosen),start,'ordinary')
                owner = File(mask,units,start+sum(x.mass for x in units))
        assert owner.reserve(self.now)==owner.end-self.now
        self.arrange(owner,rest)
        after = self.potential()
        assert self.built-w+self.free-free+after<=before+4*(self.H-h)
        self.stats['events'] += 1

    def advance(self,t):
        assert self.now<=t
        dt = t-self.now
        initial = self.potential()
        n = sum(len(p.files) for p in self.pools)
        if self.pending:
            if self.after:
                assert t<=self.limit
                self.J += dt
            else:
                self.G += dt
                self.duals[-1][self.pending.bit_length()-1] += dt
        self.area += dt*n
        self.now = t
        assert self.potential()+dt*n<=initial

    def next(self,batch=()):
        batch = tuple(map(Q,batch))
        if any(w<0 for w in batch):
            raise ValueError('expected nonnegative weights')
        n = len(self.weights)
        self.weights.extend(batch)
        self.born.extend([self.t]*len(batch))
        self.duals.append([Q(0)]*len(self.weights))
        if batch:
            mask = (1<<len(self.weights))-(1<<n)
            if any(batch):
                self.event(batch=mask)
            else:
                self.pending |= mask
                self.after = False
        while self.pools:
            p = self.earliest()
            if p.wake>self.t+1:
                break
            self.advance(p.wake)
            old = len(self.physical())
            self.event(source=p)
            assert len(self.physical())<=old
        self.advance(Q(self.t+1))
        out = self.physical()
        assert all(sum(m&f==m for f in out)==1 for m in self.cover)
        self.reads += len(out)
        self.writes += sum(self.wt(m) for m in out-self.cover)
        self.cover = out
        self.audit()
        self.t += 1
        return tuple(sorted(out))

    @property
    def cost(self):
        return self.reads+self.writes

    def audit(self):
        for _,_,plan in self.history:
            for x in plan:
                amount = max(0,min(self.now,x.end)-max(self.t,x.start))
                self.duals[-1][x.item] += amount
                self.S += amount
        assert self.writes<=self.built and self.reads<=self.area+self.J+self.G
        assert self.J<=self.free
        assert self.H<=self.B0+self.S
        assert self.built+self.free+self.area+self.potential()<=4*self.H
        assert self.cost<=4*(self.B0+self.S+self.G)
        paid = [Q(0)]*len(self.weights)
        for u in range(self.t,-1,-1):
            excess = Q(0)
            for i,d in enumerate(self.duals[u]):
                paid[i] += d
                excess += max(0,paid[i]-(self.weights[i] if self.born[i]<u else 0))
            assert excess<=self.t+1-u
            self.stats['columns'] += 1
        self.stats['prefixes'] += 1


def run(rows):
    a = Served()
    return a,[a.next(row) for row in rows]
