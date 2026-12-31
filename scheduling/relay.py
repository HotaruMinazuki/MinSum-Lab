"""Carry a booked but not yet started segment through a second scan.

Policy and exact audit for nonincreasing prices. See relay.md.
The inherited event order and zero archive are those of threshold_dynamic.py.
"""
from fractions import Fraction as Q

from served import File, pieces, split_paid, union
from served_dynamic import Decaying
from threshold import Threshold


def within_golden_charge(x, y):
    """x <= ((sqrt(5)-1)/2)*y, compared without floating point."""
    return x <= 0 or x*(x+y) <= y*y


class Relay(Threshold):
    def __init__(self):
        super().__init__()
        self.seed = None
        self.loss = self.accepted = Q(0)

    def next_row(self, row):
        return Decaying.next_row(self, row)

    def accounting(self):
        return (self.built+self.area+self.free+self.zero_credit+
                self.potential()-3*self.H-self.loss)

    def arrange(self,owner,rem):
        s,e = self.now,owner.end
        D = e-s
        assert owner.reserve(s)==D
        locked, fresh, pending, stages = [], [], [], []
        prepaid = Q(0)
        if self.seed is not None:
            mask, booked, prepaid = self.seed
            self.seed = None
            # This entry represents the already locked item in the scan.
            # Its service slots live in fresh, outside the old deadlines.
            locked.append(File(mask, (), s))
            fresh.extend(booked)
            assert sum((x.mass for x in booked), Q(0)) <= prepaid
            assert all(e <= x.start and x.end <= e+prepaid for x in booked)
        E = e+prepaid
        rem.extend(self.absorb(E))
        rem = locked + sorted(rem,key=lambda g:(g.end,g.mask))
        assert all(s<=g.end<=E for g in rem)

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
            m += prepaid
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
        m += prepaid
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

    def settle(self, p):
        f, cap, credit = self.now, p.cap, p.balance(self.now)
        anchor = p.anchor
        rest = list(p.rest)
        ready, future = split_paid(anchor.units, f)
        w = sum((x.mass for x in ready), Q(0))
        assert self.seed is None
        if p.mode == 'solo':
            assert not future and not rest and cap == f
            if not w:
                self.archive(anchor.mask, Q(0))
                return None, []
            return File(anchor.mask, self.issue(ready, cap, 'renew'), cap+w), []

        c, d = p.unpaid, p.nominal-w
        self.drop += d
        assert d >= 0 and rest
        base = rest[0]
        e = base.end
        v = e-f
        assert cap == e+c and v >= 0 and credit >= v+2*c
        need = max(Q(0), 2*(cap-f+w)-credit-3*w)
        assert need <= d
        if not within_golden_charge(need, d+c):
            # Forward the old slots [e,e+c) unchanged; append only w.
            assert v > 0 and within_golden_charge(c, d)
            self.loss += c
            assert credit+3*w+c >= v+3*(c+w)
            fresh = self.issue(ready, cap, 'forward')
            self.seed = (anchor.mask, tuple(future)+fresh, c+w)
            self.stats['forward'] += 1
            self.stats['forward_live'] += int(anchor.mass > 0)
            self.stats['forward_paid'] += int(c > 0)
            self.records.append(('forward', f, v, d, c, w, need))
            return base, rest[1:]

        self.accepted += c
        self.loss += need
        assert credit+3*w+need >= 2*(cap-f+w)
        if need:
            self.records.append(('normal', f, v, d, c, w, need))
            self.stats['normal_paid'] += 1
        if not anchor.mass and not c:
            self.archive(anchor.mask, v)
            return base, rest[1:]
        fresh = self.issue(ready, cap, 'renew')
        return File(anchor.mask, tuple(future)+fresh, cap+w), rest

    def audit(self):
        assert self.seed is None and self.accounting() <= 0
        assert self.accepted <= self.H-self.B0 <= self.S
        assert self.drop <= self.expired == self.B0-sum(self.weights)
        assert within_golden_charge(self.loss, self.drop+self.accepted)
        assert self.J <= self.free and self.transition <= self.zero_credit
        assert self.writes <= self.built
        assert self.reads <= self.area+self.G+self.J+self.transition
        assert self.cost <= 3*(self.B0+self.S)+self.G+self.loss
        # For each starting row, choose all items with a positive excess.
        paid = [Q(0)]*len(self.weights)
        for k in range(self.t,-1,-1):
            excess = Q(0)
            for i, y in enumerate(self.duals[k]):
                paid[i] += y
                excess += max(0, paid[i]-(self.rows[k][i] if self.born[i] < k else 0))
            assert excess <= self.t+1-k
            self.stats['columns'] += 1
        self.stats['prefixes'] += 1


class RelayLSM:
    """Consume sim.model.Frame instances and freeze each projected file."""
    def __init__(self):
        self.virtual = Relay()
        self.images = {}

    def next_frame(self, frame):
        row = [frame.global_weight(1 << i) for i in range(len(frame.sizes))]
        current = self.virtual.next_row(row)
        self.images = {f: self.images[f] if f in self.images else frame.project(f)
                       for f in current}
        return tuple(sorted(set(self.images.values())-{0}))


def run(rows):
    a = Relay()
    return a, [a.next_row(row) for row in rows]
