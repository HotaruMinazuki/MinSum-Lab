"""Static whole-file three-competitive rule. No change to prior weights.

All projections at an instant use the same original e and a single budget.
Locked files are materialized exactly once at the end of the scan.
"""
from fractions import Fraction as Q
from served import File,pieces,split_paid,union
from served_dynamic import Decaying


class Threshold(Decaying):
    def accounting(self):
        return self.built+self.free+self.area+self.potential()-3*self.H

    def next_row(self,row):
        row = tuple(map(Q,row))
        if row[:len(self.weights)]!=tuple(self.weights):
            raise ValueError('fixed weights required')
        return super().next_row(row)

    def audit(self):
        super().audit()
        assert self.cost<=3*(self.B0+self.S+self.G)

    def reserve_credit(self,D,A,c,m):
        return D+A+3*c-m

    def verify_payment(self,credit,l,v,m,U):
        assert credit-l+3*U>=2*(v+m)

    def metrics(self,group):
        m = sum((g.mass for g in group),Q(0))
        A = sum((g.end-self.now for g in group),Q(0))
        U = sum((g.incomplete(self.now) for g in group),Q(0))
        assert all(g.reserve(self.now)==g.end-self.now for g in group)
        assert A>=U and m>=U
        return m,A,U

    def scan(self,rem,e):
        reserve = Q(0)
        for i,g in enumerate(rem):
            if i and reserve>=e-g.end:
                return e-reserve,i,None
            reserve += g.end-self.now
            if reserve>=e-g.end:
                return g.end,i,g
        return e-reserve,len(rem),None

    def arrange(self,owner,rem):
        s,e = self.now,owner.end
        D = e-s
        assert owner.reserve(s)==D
        rem.extend(self.absorb(e))
        rem.sort(key=lambda g:(g.end,g.mask))
        locked = []
        fresh = []
        pending = []
        stages = []
        E = e

        def lock(group):
            nonlocal E
            assert group[:len(locked)]==locked
            extra = group[len(locked):]
            if not extra:
                return
            old,waiting = split_paid(pieces(extra),s)
            activated = self.issue(old,E,'early')
            nextE = E+sum((x.mass for x in activated),Q(0))
            stages.append((E,nextE,union(extra)))
            self.stats['early_batches'] += bool(activated)
            self.stats['cut_piece'] += len(activated)+len(waiting)-len(pieces(extra))
            locked.extend(extra)
            pending.extend(waiting)
            fresh.extend(activated)
            E = nextE

        def build():
            assert locked
            m,A,U = self.metrics(locked)
            assert E==e+m-U
            active = File(self.materialize(union(locked)),tuple(pending)+tuple(fresh),E)
            assert active.reserve(s)==E-s
            assert D+2*(m-U)<=self.reserve_credit(D,A,m-U,m)
            self.stats['multi_stage'] += len(stages)>1
            self.stats['physical_packs'] += len(locked)>1
            self.stats['partial'] += 0<U<m
            return active

        while True:
            assert all(s<=g.end<=E for g in rem)
            # Any file with d>e is necessarily beyond the crossing. Clamp
            # the horizon at e even if a new old-pool member ends later.
            f,j,b = self.scan(rem,e)
            assert s<=f<=e and j>=len(locked)
            outer = self.earliest()
            if outer is None or outer.wake>=f:
                break
            h = outer.wake
            j = sum(g.end<=h for g in rem)
            head = rem[:j]
            p,A,U = self.metrics(head)
            assert A<e-h
            if not head:
                assert not locked
                self.unspent(h-s)
                outer.rest.extend([owner,*rem])
                self.stats['park'] += 1
                return
            assert U<=A and p<=D+(p-U)
            lock(head)
            added = self.absorb(E)
            if not added:
                assert outer.cap>E
                outer.rest.extend([build(),owner,*rem[j:]])
                self.stats['park_early'] += 1
                self.traces.append(('park_early',s,e,h,tuple(stages)))
                return
            assert all(g.end>=h for g in added)
            self.stats['rescan'] += 1
            self.stats['tie_admitted'] += any(g.end==h for g in added)
            # New files cannot displace a locked tie.
            rem = locked+sorted(rem[j:]+added,key=lambda g:(g.end,g.mask))

        if not rem:
            self.unspent(D)
            self.allocate(owner,[],e,'solo',[owner],[owner],owner.reserve(s),owner.mass)
            return
        v,l = e-f,f-s
        count = j+int(b is not None)
        group = rem[:count]
        rest = rem[count:]
        m,A,U = self.metrics(group)
        assert group and all(g.end<=f for g in group)
        assert v<=A<=D
        c = m-U
        mode = 'cross' if b is not None else 'gap'
        lock(group)
        active = build()
        others = self.absorb(E)
        assert all(g.end>=f for g in others)
        credit = self.reserve_credit(D,A,c,m)
        self.verify_payment(credit,l,v,m,U)
        self.allocate(active,[owner,*rest,*others],f,mode,[active],[active],credit,U,c)
        self.traces.append((mode,s,e,f,tuple(stages)))

    def settle(self,p):
        s = self.now
        K = p.balance(s)
        v = p.cap-s
        selected, = [g for g in p.files if g.mask in p.chosen]
        rest = [g for g in p.files if g.mask not in p.chosen]
        ready,future = split_paid(selected.units,s)
        assert p.nominal==sum((x.mass for x in ready),Q(0))
        new = self.issue(ready,p.cap,'renew')
        if p.mode!='solo':
            self.stats['supplements'] += bool(new)
        else:
            assert not future and selected.end==s
        assert K+3*p.nominal>=2*(v+p.nominal)
        return File(selected.mask,tuple(future)+new,p.cap+p.nominal),rest


def run(rows):
    a = Threshold()
    return a,[a.next(batch) for batch in rows]
