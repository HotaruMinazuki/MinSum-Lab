"""Policy for at most three nonempty batches per full component, equal positive weights."""
from fractions import Fraction as Q
from functools import lru_cache

from .sharp_number import R
from .three_wait import FourthArrival
from .model import union

DELTA = (17*R-28)/(2*R-3)
H6 = R*DELTA
SIGMA = 15*R-24+(2-R)*DELTA
TAU = H6-29+17*R+3*(R-1)*SIGMA
H = {2: 5*R-7, 3: 6*R-9, 4: Q(33,50), 5: Q(8,25), 6: H6}
PAIR = {4: Q(69,100), 5: Q(733,1000), 6: SIGMA, 7: Q(82,100), 8: Q(86,100)}


@lru_cache(None)
def paths(old, tail):
    states = [(old,0,())]
    for u in tail:
        more = []
        for files,cost,rates in states:
            for i in range(len(files)+1):
                m = u+sum(files[i:])
                more.append((files[:i]+(m,),cost+m,rates+(i+1,)))
        states = more
    return [(cost,rates) for _,cost,rates in states]


def lines(stage, tail, times):
    """Terminal lines already scaled by R and including the entry credit."""
    n = max(2,stage)
    opts = [((n,),H.get(n,0))] if stage != 1 else [((1,),R)]
    if stage == 6:
        opts += [((1,5),0),((5,1),0)]
    head = (1,) if stage == 1 else ()
    f = {}
    for old,add in opts:
        for c,rates in paths(old,head+tail):
            if head:
                rates = rates[1:]
            price = add+R*(c+sum(a*b for a,b in zip(rates[:-1],times,strict=True)))
            j = rates[-1]
            if j not in f or price < f[j]:
                f[j] = price
    return f


def second(stage,u,v,t,side=None):
    n = max(2,stage)
    g = n+u
    d = max(Q(g,2),g-min(2-t,g-1)) if stage == 1 else g-min(u,n-t)
    at = t if side is None else side
    delay = 0
    if u and not v and at < Q(1,2):
        delay = Q(1,4) if stage == 1 else Q(1,3)
    if u and v and at < 1:
        delay = PAIR.get(stage,0)
        if stage == 6:
            d -= DELTA
    return delay,d


def plans(stage,u,v,z,t,s,delay,paired):
    n = max(2,stage)
    mass = n+u+v+z
    k = 3 if paired or not v else 4
    c = 3*int(stage==1)+u+v+z+2*t+2*s
    c += (u+delay+(v if delay else 0)) if paired else s
    f = lines(stage,(u,v,z),(t,s))
    assert c <= min(f.values())
    if stage == 3 and u == v == z == 1:
        # Only the line with all six positive batches in one file needs H6.
        end = {j:p-(H6 if j == 1 else 0) for j,p in f.items()}
    else:
        end = {j:p-H.get(mass,0) for j,p in f.items()}
    D = max((end[1]-p)/(R*(j-1)) for j,p in end.items() if j>1)
    assert D >= 0
    budget = end[1]+R*D-c-2*D-mass
    fee = u+v
    out = {}
    if c+fee <= min(f.values()) and fee <= budget:
        out["now"] = (0,D)
    if k == 3 and D <= budget:
        out["wait"] = (None,D)
    y = max([0]+[(c+fee+z-p)/(R*j-k) for j,p in f.items() if R*j>k])
    if (y <= D and fee+z+(k-2)*y <= budget
            and all(c+k*y+fee+z <= p+R*j*y for j,p in f.items())):
        out["later"] = (y,D)
    return out


class ThreeEqual:
    """Same step interface as EqualWait. Every nonempty arrival counts."""

    def __init__(self):
        self.unit = None
        self.early_count = 0
        self.n = self.old = self.first = self.second = self.third = 0
        self.u = self.v = self.z = 0
        self.special = False
        self.events = []

    def finish(self, day, why):
        self.events.append((day, why))
        self.old |= self.first | self.second | self.third
        self.n += self.u+self.v+self.z
        self.first = self.second = self.third = self.u = self.v = self.z = 0
        self.special = False
        return (self.old,)

    def step(self, day, batch, cover, weight):
        if union(cover) != self.old | self.first | self.second | self.third:
            raise ValueError("inconsistent prior cover")
        w = weight(batch) if batch else 0
        if w:
            if self.unit is None:
                self.unit = Q(w)
            elif self.unit != w:
                raise ValueError("unequal positive batch masses")
        if self.n == 0:
            self.old |= batch
            self.n = int(bool(w))
            return (self.old,) if self.old else ()
        if self.n == 1:
            if batch:
                self.early_count = self.early_count+1 if self.first else 1
                if self.early_count > 3:
                    raise FourthArrival("fourth arrival before full merge")
            if w:
                self.old |= batch | self.first
                self.first = 0
                self.n = 2
                self.special = True
                self.events.append((day,"bootstrap"))
                return (self.old,)
            if batch:
                self.first |= batch
                self.start = day
            if not self.first:
                return (self.old,)
            if day-self.start+1 >= self.unit:
                return self.finish(day,"zero")
            return self.old, self.first
        if batch:
            if self.third:
                raise FourthArrival("fourth arrival before full merge")
            if not self.first:
                self.start, self.first, self.u = day, batch, int(bool(w))
                self.end = 1 if self.special else self.n
            elif not self.second:
                self.t = Q(day-self.start)/self.unit
                self.start, self.second, self.v = day, batch, int(bool(w))
                self.delay,self.end = second(1 if self.special else self.n,self.u,self.v,self.t)
                self.events.append((day, "delay" if self.delay else "immediate"))
            else:
                s = Q(day-self.start)/self.unit
                self.paired = s >= self.delay
                self.start, self.third, self.z = day, batch, int(bool(w))
                actions = plans(1 if self.special else self.n,self.u,self.v,self.z,self.t,s,
                                self.delay,self.paired)
                assert actions
                mode = next(iter(actions))
                self.combine, self.end = actions[mode]
                self.events.append((day, mode))
        if not self.first:
            return (self.old,)
        age = Q(day-self.start+1)/self.unit
        if age >= self.end:
            return self.finish(day, "three" if self.third else "two" if self.second else "one")
        if not self.second:
            return self.old, self.first
        if not self.third:
            if age < self.delay:
                return self.old, self.first, self.second
            return self.old, self.first | self.second
        if self.combine is not None and age >= self.combine:
            return self.old, self.first | self.second | self.third
        if self.paired:
            return self.old, self.first | self.second, self.third
        if self.v == 0:
            return self.old, self.first, self.second | self.third
        return self.old, self.first, self.second, self.third
