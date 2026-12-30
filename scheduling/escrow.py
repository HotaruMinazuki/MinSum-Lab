"""Two-stage whole-file compaction with a designated mature file.

The event framework and comparison audit follow precursor.py.  A short prefix
can trigger alone before its nominal target.  Its successor then has a marked
first file and a smaller prepacking budget.  See escrow.md.
"""
from dataclasses import dataclass, replace
from fractions import Fraction as Q
from precursor import Precursor, Pool, File, Group, union, bits


@dataclass(frozen=True, slots=True)
class Reservation(Pool):
    aside: File | None
    carry: Q
    label: str

    @property
    def files(self):
        return (self.owner,) + (() if self.group is None else (self.group,)) + (
            () if self.aside is None else (self.aside,)) + self.outside


class Escrow(Precursor):
    t = Q(21,19)
    alpha = Q(16,11)
    ratio = 2+t+alpha
    epsilon = Q(1,32768)
    c = 1+1/alpha-alpha*t
    a = 1+1/alpha+alpha

    def __init__(self,dynamic=False):
        super().__init__(dynamic)
        self.saved = Q(0)
        self.groupmass = {}
        self.traces = []

    def check_mark(self,D,L,z):
        assert 0<L<=Q(3,25)*D and z>=self.c*D+self.a*L

    def hold_front(self,D,L,Z,p,b,x):
        return bool(L)

    def arrange(self,owner,rem,L,Z):
        s = self.now
        D = owner.end-s
        g,beta = self.alpha,self.t
        assert L>=0
        assert (Z is None) == (L == 0)
        if Z is not None:
            assert Z.end == s and Z in rem
            self.check_mark(D,L,Z.mass)
        rem.sort(key=lambda x:(x.end,x!=Z,x.mask))
        assert all(s <= h.end <= owner.end for h in rem)
        assert not L or rem[0]==Z
        q = beta*D-L
        n,p = 0,Q(0)
        for h in rem:
            if p+h.mass>q:
                break
            p += h.mass
            n += 1
        part,outside = rem[:n],tuple(rem[n:])
        b = outside[0] if outside else None
        d = b.end if b else owner.end
        x = d-s
        join = False
        apart = group = None
        delay = ext = m = carry = Q(0)
        if not part:
            f = d
            join = bool(b)
            name = 'large' if b else 'solo'
        else:
            earliest = max(part[-1].end,s+(D+L-g*p)/beta)
            if earliest <= d:
                name = 'ordinary'
                f = earliest
            else:
                assert b and d < owner.end and p+b.mass>q
                f = d
                if D+L+p-beta*x <= g*(p+b.mass):
                    name = 'pair'
                    join = True
                elif not self.hold_front(D,L,Z,p,b.mass,x):
                    name = 'pass'
                    carry = D+L-g*p-beta*x
                    self.check_mark(D-x,carry,b.mass)
                    self.check_mark(D-x+p,carry,b.mass)
                    self.stats['repeated_pass'] += int(L>0)
                else:
                    name = 'triple'
                    join = True
                    delay = x
                    assert part[0] == Z and Z.mass>=delay
                    apart = replace(Z,end=f)
                    self.saved += delay
                    part = part[1:]
        if part:
            m = sum(h.mass for h in part)
            ext = f-part[-1].end
            self.retire(part)
            self.charge(part)
            gid = len(self.groups)+1
            self.groups[gid] = Group(s,ext)
            self.groupmass[gid] = m
            group = File(union(part),m,f,gid)
            self.stats['packed'] += int(len(part)>1)
            self.stats['extended'] += int(ext>0)
        self.extension += delay+ext
        pool = Reservation(owner,group,outside,join,apart,carry,name)
        assert pool.due == f and len(pool.files)<=1+len(rem)
        assert L+m+ext+delay <= beta*D
        M = owner.mass if not rem else (p+(b.mass if join else 0))
        Qsrc = delay+((f-s)+(m if join else 0) if group else 0)
        assert L+Qsrc+owner.end-f <= beta*(f-s)+g*M+carry
        self.stats[name] += 1
        if name in ('pass','triple') or L:
            self.traces.append(tuple(map(str,(s,name,D,L,p,b.mass if b else 0,
                                              f,carry,delay))))
        self.pools.append(pool)

    def activate(self,fresh=None,source=None):
        s = self.now
        rem = []
        Z = None
        L = Q(0)
        if fresh is not None:
            mask,w = fresh
            v = Q(0)
            self.B += w
        else:
            self.pools.remove(source)
            v = source.owner.end-s
            if source.solo:
                taken = [source.owner]
            else:
                taken = [h for h in (source.group,source.aside) if h]
                if source.overflow:
                    taken.append(source.outside[0])
                if source.carry:
                    L,Z = source.carry,source.outside[0]
                    self.stats['pass_triggered'] += 1
                rem.extend(h for h in source.files if h not in taken)
                if source.group:
                    self.groups[source.group.packed].source = True
            assert taken and all(h.end==s for h in taken)
            self.retire(taken)
            if len(taken)>1:
                self.charge(taken)
                self.stats['joined'] += 1
            if len(taken)==3:
                self.stats['triple_triggered'] += 1
            mask = union(taken)
            M = sum(h.mass for h in taken)
            self.N += M
            w = self.wt(mask)
            self.stats['lossy_activation'] += int(w<M)
        assert w > 0 and v >= 0
        e = s+v+w
        self.service.append((mask,w,s+v,e))
        self.H += w
        self.V += v
        keep = []
        for a in self.pools:
            if a.owner.end <= e:
                rem.extend(a.files)
                self.stats['captured'] += 1
                if isinstance(a,Reservation):
                    self.stats['captured_'+a.label] += 1
            else:
                keep.append(a)
        self.pools = keep
        self.arrange(File(mask,w,e),rem,L,Z)
        self.stats['activations'] += 1

    def audit(self,t):
        y = [Q(0)]*len(self.weights)
        for mask,w,start,end in self.service:
            length = min(end,t+1)-max(start,t)
            if length>0:
                self.stats['lossy_service'] += int(self.wt(mask)<w)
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
        assert self.H <= self.B+self.S and self.N <= self.H
        assert self.first <= self.H
        assert self.writes <= self.B+self.first+self.repeat-self.rebate
        total = self.saved
        for gid,h in self.groups.items():
            m = self.groupmass[gid]
            if h.source:
                total += h.stop-h.start+(m if h.billed else 0)
            else:
                total += m+h.extension
        assert self.reads <= self.S+self.V+total-self.repeat+self.rebate+(self.H-self.first)
        assert self.V+total <= self.t*self.H+self.alpha*self.N
        assert self.cost <= self.B+self.S+self.H+self.V+total
        assert self.cost <= self.ratio*(self.B+self.S)
        assert self.ratio*(1+self.epsilon)<Q(114,25)
        self.stats['prefixes'] += 1


def run(data,dynamic=False):
    a = Escrow(dynamic)
    step = a.next_row if dynamic else a.next
    return a,[step(b) for b in data]
