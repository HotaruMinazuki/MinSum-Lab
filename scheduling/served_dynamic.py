"""Whole-file compaction under arbitrary per-record nonincreasing costs.

Use Decaying().next_row(row) on successive full rows. Empty mass is real
data with zero cost. The implementation audits every elementary transition.
"""
from dataclasses import dataclass,replace
from collections import Counter
from fractions import Fraction as Q
from served import File,Unit,Served,pieces,split_paid,union,bits


@dataclass(slots=True)
class Contract:
    anchor: File
    rest: list
    wake: Q
    mode: str
    chosen: tuple
    pledged: tuple
    credit: Q
    origin: Q
    nominal: Q
    unpaid: Q = Q(0)

    @property
    def files(self):
        return [self.anchor,*self.rest]

    @property
    def cap(self):
        return self.anchor.end

    def balance(self,s):
        return self.credit-len(self.pledged)*(s-self.origin)

    def reserve(self,s):
        held = self.balance(s)
        separate = Q(0)
        for f in self.files:
            if f.mask in self.pledged:
                held -= f.reserve(s)
            else:
                separate += f.reserve(s)
        assert held>=0
        return self.balance(s)+separate


class Decaying(Served):
    def __init__(self):
        super().__init__()
        self.rows = []
        self.drop = self.expired = self.E = self.extra = Q(0)
        self.transition = self.zero_credit = self.horizon = Q(0)
        self.witness = None
        self.native = 0  # began positive and never entered the zero archive
        self.records = []

    def physical(self):
        files = [f for p in self.pools for f in p.files]
        seen = union(files)
        assert not seen&self.pending and self.wt(self.pending)==0
        assert (seen|self.pending)==(1<<len(self.weights))-1
        assert all(f.mass==self.wt(f.mask) for f in files)
        assert all(f.mask&self.native for f in files)
        assert not self.pending&self.native
        assert all(p.wake<=f.end<=p.cap for p in self.pools for f in p.files)
        return frozenset([f.mask for f in files]+([self.pending] if self.pending else []))

    def resize(self,f):
        # Retain the earliest service positions of each record.  Previously
        # paid positions that disappear can never be reassigned.
        left = Counter({i:self.weights[i] for i in bits(f.mask)})
        kept = []
        for x in sorted(f.units,key=lambda y:(y.item,y.start)):
            size = min(left[x.item],x.mass)
            if size:
                kept.append(Unit(x.item,x.start,x.start+size))
                left[x.item] -= size
            if size<x.mass:
                self.expired += x.mass-size
                self.E += max(0,min(x.end,self.now)-x.start-size)
        assert not any(left.values())
        return replace(f,units=tuple(kept))

    def allocate(self,owner,rest,when,mode,chosen,pledged,credit,nominal,unpaid=Q(0)):
        p = Contract(owner,rest,when,mode,tuple(h.mask for h in chosen),
                     tuple(h.mask for h in pledged),credit,self.now,nominal,unpaid)
        p.reserve(self.now)
        self.pools.append(p)
        self.stats[mode] += 1

    def arrange(self,owner,rem):
        s,e = self.now,owner.end
        D = e-s
        rem.extend(self.absorb(e))
        rem.sort(key=lambda f:(f.end,f.mask))
        assert D>=0 and all(s<=f.end<=e for f in rem)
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
                self.unspent(h-s)
            outer.rest.extend([owner,*rem[j:]])
            self.stats['park'] += 1
            return
        if not rem:
            self.unspent(D)
            self.allocate(owner,[],e,'solo',[owner],[owner],owner.reserve(s),owner.mass)
            return
        v,dt = e-f,f-s
        head = rem[:j]
        p = sum((h.mass for h in head),Q(0))
        if b is None:
            assert p==v
            A = sum(h.reserve(s) for h in head)
            unpaid = sum(h.incomplete(s) for h in head)
            whole = self.pack(head,f)
            self.allocate(owner,[whole,*rem[j:]],f,'gap',[whole],[whole],
                          D+A-p,p,unpaid)
            return
        assert b.end==f and (p<v or p==v==0)
        tail = rem[j+1:]
        if b.mass>=v+p:
            if head:
                tail.append(self.pack(head,f))
            else:
                self.unspent(dt)
            self.allocate(owner,[b,*tail],f,'direct',[b],[b],b.reserve(s)+v-p,b.mass)
            return
        group = [*head,b]
        m = p+b.mass
        assert 0<p<v<=m
        A = sum(h.reserve(s) for h in group)
        U = sum(h.incomplete(s) for h in group)
        if m<=D:
            whole = self.pack(group,f)
            self.allocate(owner,[whole,*tail],f,'whole',[whole],[whole],D+A-m,m,U)
            return
        c = m-U
        assert 0<=c and U<=A and dt<m-v
        if 3*c<m:
            packed = self.pack(head,f)
            if p<=2*b.mass:
                mode = 'hold_two'
                targets = [packed,b]
                nominal = m
                assert A-dt>=v-b.mass
            else:
                mode = 'hold_one'
                targets = [packed]
                nominal = p
                assert 2*(A-dt)>v
            credit = D+A-p
            self.allocate(owner,[packed,b,*tail],f,mode,targets,[packed,b],
                          credit,nominal)
        else:
            mode = 'early'
            done,waiting = split_paid(pieces(group),s)
            activation = self.issue(done,e,'early')
            active = File(self.materialize(union(group)),tuple(waiting)+activation,e+c)
            assert active.reserve(s)<=D+c+A
            tail.extend(self.absorb(e+c))
            assert all(f<=h.end<=e+c for h in tail)
            credit = D+A+4*c-m
            self.allocate(active,[owner,*tail],f,mode,[active],[active],credit,U)
            self.stats['partial_early'] += int(U>0)
        self.traces.append(tuple(map(str,(s,mode,f,D,p,b.mass,c,U,credit))))

    def archive(self,m,v,fresh=False):
        assert self.wt(m)==0 and m
        candidate = m if fresh else m&self.native
        assert candidate
        self.pending |= m
        self.witness = candidate.bit_length()-1
        self.native &= ~m
        self.horizon = self.now+v
        self.zero_credit += v
        self.after = False
        self.stats['archived'] += 1

    def settle(self,p):
        # Only a plan that actually fires may claim the lost mass.  A
        # canceled plan contributes no loss request and no service top-up.
        f = self.now
        v = p.cap-f
        selected = [h for h in p.files if h.mask in p.chosen]
        assert len(selected)==len(p.chosen)
        remain = [h for h in p.files if h.mask not in p.chosen]
        K = p.balance(f)
        if p.mode=='early':
            old,early = split_paid(p.anchor.units,f)
            survives = sum((x.mass for x in old),Q(0))
            d = p.nominal-survives
            assert d>=0
            self.drop += d
            late = self.issue(old,p.cap,'late')
            new = File(p.anchor.mask,tuple(early)+late,p.cap+survives)
            assert K+4*survives+d>=2*(v+survives)
            if d:
                self.stats['early_loss'] += 1
            self.records.append((p.mode,f,p.nominal,survives,v,K,d))
            return new,remain
        assert all(h.end==f for h in selected)
        m = p.nominal
        raw = union(selected)
        w = self.wt(raw)
        d = m-w
        assert d>=0
        self.drop += d
        bonus = max(0,d-p.unpaid) if p.mode in ('whole','gap') else Q(0)
        self.extra += bonus
        if bonus:
            self.stats['extra_receipt'] += 1
        if d:
            self.stats['loss_'+p.mode] += 1
            self.records.append((p.mode,f,m,w,v,K,d))
        if p.mode=='hold_one' and K+d+4*w<2*(v+w):
            assert d>0 and K+d>=v and p.anchor in remain
            self.stats['reset'] += 1
            self.records.append(('reset',f,m,w,v,K,d))
            return p.anchor,p.rest
        multi = len(selected)>1
        assert K+d+bonus+4*w >= 2*(v+w)+(w if multi else 0)
        if not w:
            self.archive(raw,v)
            if not remain:
                assert v==0
                return None,[]
            anchor = max(remain,key=lambda h:h.end)
            assert anchor.end==p.cap
            remain.remove(anchor)
            return anchor,remain
        if multi:
            raw = self.materialize(raw)
        plan = self.issue(pieces(selected),p.cap,'ordinary')
        return File(raw,plan,p.cap+w),remain

    def accounting(self):
        return (self.built+self.free+self.zero_credit+self.area+self.potential()
                -4*self.H+self.B0-self.drop-self.extra)

    def event(self,source=None,batch=0):
        before = self.accounting()
        self.after = True
        if source is None:
            w = self.wt(batch)
            self.B0 += w
            seed = [Unit(i,self.now-self.weights[i],self.now)
                    for i in bits(batch) if self.weights[i]]
            plan = self.issue(seed,self.now,'birth')
            owner = File(self.materialize(batch),plan,self.now+w)
            rest = []
        else:
            assert source.wake==self.now
            self.pools.remove(source)
            self.stats['fired_'+source.mode] += 1
            owner,rest = self.settle(source)
        if owner is not None:
            self.arrange(owner,rest)
        assert self.accounting()<=before
        self.stats['events'] += 1

    def advance(self,t):
        s = self.now
        dt = t-s
        assert dt>=0
        initial = self.accounting()
        if self.pending:
            bridge = max(0,min(t,self.horizon)-s)
            self.transition += bridge
            if self.after:
                assert t<=self.limit
                self.J += dt-bridge
            else:
                self.G += dt-bridge
                self.duals[-1][self.witness] += dt-bridge
        for p in self.pools:
            for h in p.files:
                for x in h.units:
                    amount = max(0,min(x.end,t)-max(s,x.start))
                    self.duals[-1][x.item] += amount
                    self.S += amount
            self.area += dt*len(p.files)
        self.now = t
        assert self.accounting()<=initial

    def next(self,batch=()):
        return self.next_row(tuple(self.weights)+tuple(batch))

    def run_until(self,end):
        while self.pools:
            p = self.earliest()
            if p.wake>end:
                break
            self.advance(p.wake)
            old = len(self.physical())
            self.event(source=p)
            assert len(self.physical())<=old
        self.advance(end)

    def next_row(self,row):
        row = tuple(map(Q,row))
        n = len(self.weights)
        if (len(row)<n or any(x<0 for x in row) or
                any(x>y for x,y in zip(row,self.weights))):
            raise ValueError('rows must be nonnegative and nonincreasing')
        initial = self.potential()
        self.weights = row
        self.rows.append(row)
        for p in self.pools:
            p.anchor = self.resize(p.anchor)
            p.rest = [self.resize(h) for h in p.rest]
        assert self.potential()<=initial
        self.born.extend([self.t]*(len(row)-n))
        self.duals.append([Q(0)]*len(row))
        if len(row)>n:
            batch = (1<<len(row))-(1<<n)
            if self.wt(batch)>0:
                self.native |= sum(1<<i for i in bits(batch) if row[i]>0)
                self.event(batch=batch)
            else:
                self.archive(batch,Q(0),fresh=True)
        self.run_until(Q(self.t+1))
        out = self.physical()
        assert all(sum(m&f==m for f in out)==1 for m in self.cover)
        self.reads += len(out)
        self.writes += sum(self.wt(m) for m in out-self.cover)
        self.cover = out
        self.audit()
        self.t += 1
        return tuple(sorted(out))

    def audit(self):
        assert self.drop<=self.expired==self.B0-sum(self.weights)
        assert self.extra<=self.E
        assert self.H+self.E<=self.B0+self.S
        assert self.accounting()<=0
        assert self.J<=self.free and self.transition<=self.zero_credit
        assert self.writes<=self.built and self.reads<=self.area+self.G+self.J+self.transition
        assert self.cost<=4*(self.B0+self.S+self.G)
        paid = [Q(0)]*len(self.weights)
        for k in range(self.t,-1,-1):
            excess = Q(0)
            for i,y in enumerate(self.duals[k]):
                paid[i] += y
                excess += max(0,paid[i]-(self.rows[k][i] if self.born[i]<k else 0))
            assert excess<=self.t+1-k
            self.stats['columns'] += 1
        self.stats['prefixes'] += 1


def run(rows):
    a = Decaying()
    return a,[a.next_row(row) for row in rows]
