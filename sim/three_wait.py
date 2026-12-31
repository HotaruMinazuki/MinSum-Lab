"""Equal positive batch weights, at most three arrivals before a reset."""
from fractions import Fraction as Q
from functools import lru_cache

from .model import union

R = Q(33, 20)
DEFER = {4: Q(69,100), 5: Q(147,200), 6: Q(39,50), 7: Q(41,50), 8: Q(43,50)}


class FourthArrival(ValueError):
    """The input has left the game in THREE_WAIT.md."""


def reserve(n):
    return {2: Q(5,4), 3: Q(9,10), 4: Q(3,5), 5: Q(3,10), 6: Q(1,20)}.get(n, Q(0))


def second(n, special, u, v, t):
    g = n+u
    if special:
        assert n == 2
        finish = max(Q(g,2), g-min(2-t, g-1))
    else:
        finish = g-min(u, n-t)
    delay = Q(0)
    if u and not v and t < Q(1,2):
        delay = Q(1,4) if special else Q(1,3)
    if u and v and t < 1:
        delay = DEFER.get(n, Q(0))
    return delay, finish


@lru_cache(None)
def lines(n, special, tail):
    """All offline stack costs, as (write cost, interval read counts)."""
    prefix = (1,1) if special else (n,)
    partial = {((), 0 if special else -n, ())}
    for i, mass in enumerate(prefix+tail):
        more = set()
        for stack, cost, counts in partial:
            for j in range(len(stack)+1):
                new = sum(stack[j:])+mass
                rates = counts+(j+1,) if i >= len(prefix) else counts
                more.add((stack[:j]+(new,), cost+new, rates))
        partial = more
    return sorted({(cost, counts) for _,cost,counts in partial})


def prices(n, special, tail, elapsed):
    f = {}
    for b, rates in lines(n, special, tail):
        j = rates[-1]
        v = b+sum(x*y for x,y in zip(rates[:-1], elapsed, strict=True))
        f[j] = min(f.get(j,v), v)
    return f


def plans(n, special, u, v, z, t, s, delay, paired):
    """Feasible actions with the times of consolidation and full merge."""
    f = prices(n, special, (u,v,z), (t,s))
    d = max(Q(f[1]-price,j-1) for j,price in f.items() if j > 1)
    assert d >= 0
    old = u+v
    mass = n+old+z
    credit = 0 if special else reserve(n)
    # If v=0 before a delayed pair, attach its unpaid zero file to z for free.
    k = 3 if paired or v == 0 else 4
    c = 3*int(special)+old+z+2*t+2*s-credit
    c += u+delay+(v if delay else 0) if paired else s
    result = {}
    budget = R*(f[1]+d)-reserve(mass)-mass-c-2*d
    if c+old <= R*min(f.values()) and old <= budget:
        result["now"] = (Q(0), d)
    if k == 3 and d <= budget:
        result["wait"] = (None, d)
    y = max([Q(0)]+[(c+old+z-R*p)/(R*j-k) for j,p in f.items() if R*j > k])
    if (y <= d and old+z+(k-2)*y <= budget
            and all(c+k*y+old+z <= R*(p+j*y) for j,p in f.items())):
        result["later"] = (y,d)
    return result


class ThreeWait:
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
                self.delay,self.end = second(self.n,self.special,self.u,self.v,self.t)
                self.events.append((day, "delay" if self.delay else "immediate"))
            else:
                s = Q(day-self.start)/self.unit
                self.paired = s >= self.delay
                self.start, self.third, self.z = day, batch, int(bool(w))
                actions = plans(self.n,self.special,self.u,self.v,self.z,self.t,s,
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
