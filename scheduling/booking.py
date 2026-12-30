"""Rejected candidate. Its proposed comparator column already fails on 1,1,1.

All quantities are exact rationals. The reference implementation keeps past
bookings for audit even after their payment and retirement. A swallowed
reservation still has a service interval, but no scheduling wake-up.
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from collections import Counter
from precursor import bits,union


@dataclass(frozen=True,slots=True)
class File:
    mask: int
    mass: Q
    end: Q


@dataclass(slots=True)
class Booking:
    uid: int
    made: Q
    ready: Q
    start: Q
    owner: File
    parent: int
    kind: str
    used: bool = False
    victim: int = 0

    @property
    def wait(self):
        return self.start-self.ready

    @property
    def D(self):
        return self.owner.end-self.ready


@dataclass(slots=True)
class Pool:
    lead: Booking
    rest: list

    @property
    def files(self):
        return [self.lead.owner,*self.rest]

    @property
    def cap(self):
        return self.lead.owner.end

    @property
    def wake(self):
        return self.lead.ready


class Scheduler:
    gamma = Q(6,5)
    ratio = 3+1/gamma
    epsilon = Q(1,32768)

    def __init__(self,record_obstructions=False):
        self.record_obstructions = record_obstructions
        self.obstructions = []
        self.now = Q(0)
        self.t = 0
        self.pools = []
        self.entries = {}
        self.steps = []
        self.weights = []
        self.real = []
        self.born = []
        self.duals = []
        self.stats = Counter()
        self.fences = {}
        self.due = {}
        self.births = 0
        self.cover = frozenset()
        self.B0 = self.pack = self.delay = self.S = Q(0)
        self.reads = self.writes = Q(0)

    def weight(self,mask):
        return sum((self.weights[i] for i in bits(mask)),Q(0))

    def book(self,mask,ready,start,parent,kind):
        w = self.weight(mask)
        assert w>0 and self.now<=ready<=start
        if parent and kind!='conflict':
            assert self.gamma*(start-ready)<=w
        assert start-ready<=w
        for i in bits(mask):
            assert self.fences.get(i,Q(0))<=start
            assert self.due.get(i,Q(0))<=ready
            self.due[i] = start+w
        for i in range(len(self.weights)):
            self.fences[i] = max(self.fences.get(i,Q(0)),start+w)
        uid = len(self.entries)+1
        a = Booking(uid,self.now,ready,start,File(mask,w,start+w),parent,kind)
        self.entries[uid] = a
        self.stats[kind] += 1
        return a

    def absorb(self,e):
        rest,keep = [],[]
        for q in self.pools:
            if q.cap<=e:
                assert not q.lead.used and self.now<=q.wake
                rest.extend(q.files)
                self.stats['swallowed'] += 1
            else:
                keep.append(q)
        self.pools = keep
        return rest

    def earliest(self):
        return min(self.pools,key=lambda q:(q.wake,-q.cap,q.lead.uid),default=None)

    def cutoff(self,rem,e):
        p = Q(0)
        for j,b in enumerate(rem):
            need = self.gamma*(e-b.end)
            if p and p>=need:
                return e-p/self.gamma,j,None
            if p+b.mass>=need:
                return b.end,j,b
            p += b.mass
        return e-p/self.gamma,len(rem),None

    def awake(self,pool):
        A = pool.lead
        assert self.now==A.ready and not A.used
        A.used = True
        s,e = self.now,pool.cap
        rem = pool.rest+self.absorb(e)
        rem.sort(key=lambda f:(f.end,f.mask))
        assert all(s<=f.end<=e for f in rem)
        f,j,b = self.cutoff(rem,e)
        assert s<=f<=e
        external = self.earliest()
        conflict = external is not None and external.wake<f
        if conflict:
            f = external.wake
            j = sum(h.end<=f for h in rem)
            b = None
        head,tail = rem[:j],rem[j:]
        p = sum((h.mass for h in head),Q(0))
        v = e-f
        park = conflict and p<=v
        new_mask = None
        action = 'park'
        gap = Q(0)
        if conflict:
            assert p<self.gamma*v
            if not park:
                action = 'conflict'
                new_mask = union(head)
        elif not rem:
            action = 'self'
            new_mask = A.owner.mask
            assert f==e
        elif b is None:
            assert p==self.gamma*v and p>0
            action = 'gap'
            new_mask = union(head)
        elif b.mass>=self.gamma*v:
            assert not p or p<self.gamma*v
            action = 'large'
            new_mask = b.mask
            tail = tail[1:]
        else:
            assert p<self.gamma*v<=p+b.mass<2*self.gamma*v
            action = 'cross'
            head = [*head,b]
            tail = tail[1:]
            new_mask = union(head)
        m = sum((h.mass for h in head),Q(0))
        if head:
            assert all(h.end<=f for h in head)
            self.pack += m
            gap = f-s
            self.delay += gap
            if len(head)>1:
                self.stats['physical_pack'] += 1
            if action in ('park','large'):
                tail.append(File(union(head),m,f))
        if action!='self':
            tail.append(A.owner)
        assert all(h.end>=f for h in tail)
        charge = m+gap
        if park:
            assert charge<=A.D and external.cap>e
            external.rest.extend(tail)
            self.stats['park'] += 1
            self.steps.append((A.uid,0,charge,action,f,m))
            return
        C = self.book(new_mask,f,e,A.uid,action)
        assert charge<=A.D+C.owner.mass-v
        assert charge<=A.D+(2*self.gamma-1)*v
        self.steps.append((A.uid,C.uid,charge,action,f,m))
        tail.extend(self.absorb(C.owner.end))
        assert all(f<=r.end<=C.owner.end for r in tail)
        if conflict:
            if external.cap>C.owner.end:
                C.victim = C.uid
                external.rest.extend([C.owner,*tail])
                self.stats['self_surrender'] += 1
                return
            C.victim = external.lead.uid
            self.stats['external_surrender'] += 1
        self.pools.append(Pool(C,tail))

    def next(self,batch=()):
        batch = tuple(map(Q,batch))
        if any(w<0 for w in batch):
            raise ValueError('birth weights must be nonnegative')
        n = len(self.weights)
        if batch:
            self.births += 1
            self.real.extend(batch)
            self.weights.extend(batch)
            self.born.extend([self.t]*len(batch))
            if not any(batch):
                self.weights[n] += self.epsilon/2**self.births
            mask = (1<<len(self.weights))-(1<<n)
            fresh = self.book(mask,self.now,self.now,0,'fresh')
            self.B0 += fresh.owner.mass
            self.awake(Pool(fresh,[]))
        while self.pools:
            p = self.earliest()
            if p.wake>self.t+1:
                break
            old = sum(len(p.files) for p in self.pools)
            assert self.now<=p.wake
            self.now = p.wake
            self.pools.remove(p)
            self.awake(p)
            assert sum(len(p.files) for p in self.pools)<=old
        self.now = Q(self.t+1)
        files = [f for p in self.pools for f in p.files]
        assert union(files)==(1<<len(self.weights))-1
        assert all(self.now<p.wake<=h.end<=p.cap for p in self.pools for h in p.files)
        out = frozenset(f.mask for f in files)
        assert all(sum(m&f==m for f in out)==1 for m in self.cover)
        self.reads += len(out)
        self.writes += sum(self.real[i] for m in out-self.cover for i in bits(m))
        self.cover = out
        self.audit()
        self.t += 1
        return tuple(sorted(out))

    @property
    def cost(self):
        return self.reads+self.writes

    def audit(self):
        T = self.now
        active = [h for h in self.entries.values() if h.ready<=T]
        H,V = sum((h.owner.mass for h in active),Q(0)),sum((h.wait for h in active),Q(0))
        unused = sum((h.D for h in active if not h.used),Q(0))
        tail = sum((max(0,h.owner.end-T) for h in active),Q(0))
        claims,victims = Q(0),set()
        y = [Q(0)]*len(self.weights)
        for h in active:
            r = min(T,h.owner.end)-max(T-1,h.start)
            if r>0:
                for i in bits(h.owner.mask):
                    y[i] += self.weights[i]*r/h.owner.mass
            if h.victim:
                b = self.entries[h.victim]
                assert not b.used and b.ready==h.ready and b.D>=h.wait
                assert b.uid not in victims
                victims.add(b.uid)
                claims += h.wait
        self.S += sum(y)
        self.duals.append(y)
        assert H<=self.B0+self.S and claims<=unused
        assert V<=((H-self.B0)/self.gamma+(1-1/self.gamma)*claims)
        pending,uncovered,overlap = 0,0,0
        pend_wait = Q(0)
        for uid,cid,charge,kind,f,m in self.steps:
            if cid and f>T:
                A,C = self.entries[uid],self.entries[cid]
                assert A.ready<=T<A.owner.end
                assert not pending&A.owner.mask
                pending |= A.owner.mask
                overlap |= uncovered&C.owner.mask
                uncovered |= C.owner.mask
                pend_wait += C.wait
        self.stats['overlapping_pending_prefixes'] += bool(overlap)
        assert pend_wait<=tail and pend_wait<=2*self.B0
        assert self.writes<=self.B0+self.pack
        assert self.reads<=H+V-tail+self.delay
        assert self.pack+self.delay<=H+V-unused+(H-self.B0-V)+(2*self.gamma-1)*pend_wait
        assert self.cost<=3*H+V-unused+(2*self.gamma-2)*pend_wait
        assert self.cost<=self.ratio*H
        charges = [Q(0)]*len(self.weights)
        for u in range(self.t,-1,-1):
            over = Q(0)
            for i,k in enumerate(self.duals[u]):
                charges[i] += k
                over += max(0,charges[i]-(self.weights[i] if self.born[i]<u else 0))
            if over>self.t+1-u:
                self.obstructions.append((u,self.t+1,over))
                if not self.record_obstructions:
                    raise AssertionError(self.obstructions[-1])
            self.stats['columns'] += 1
        self.stats['prefixes'] += 1


def run(rows):
    a = Scheduler()
    return a,[a.next(row) for row in rows]
