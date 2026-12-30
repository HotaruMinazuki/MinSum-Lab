"""Fixed-weight specialization of research/FIVE_WHOLE.md.

The scheduling state is just masks, deadlines, root bases and prefixes. No
unbounded loop over isolated sub-unit renewals is needed. The optional audit
log stores service integrals separately and never enters a decision.
"""
from __future__ import annotations
from dataclasses import dataclass
from fractions import Fraction as F
from .transfer import bits, union


@dataclass(frozen=True,slots=True)
class File:
    mask: int
    due: F


@dataclass(frozen=True,slots=True)
class Pool:
    base: int
    head: int
    end: F
    outside: tuple[File,...]

    @property
    def due(self):
        return self.outside[0].due if self.outside else self.end

    @property
    def main(self):
        return self.base | self.head


class StaticWhole:
    def __init__(self, *, audit=False):
        self.audit = audit
        self.pools = []
        self.now = self.initial = self.issued = self.taken = F(0)
        self.build = self.read = self.zero_time = F(0)
        self.zero = self.universe = self.skipped = 0
        self.weights = {}
        self.timeline = []
        self.events = []
        self.archives = []
        self.guard = None

    def _w(self, mask):
        return sum((self.weights[b] for b in bits(mask)), F(0))

    def _activate(self, batch=0):
        preexisting = self._snapshot() if self.audit else ()
        old, inherited, released = [], 0, 0
        start = self.now
        candidates = []
        for p in self.pools:
            if p.due > self.now:
                old.append(p)
                continue
            if p.end <= self.now:
                released |= p.main | union(f.mask for f in p.outside)
            else:
                inherited |= p.base
                start = max(start,p.end)
                selected = p.head
                for f in p.outside:
                    if f.due <= self.now:
                        selected |= f.mask
                    else:
                        candidates.append(f)
                assert self._w(selected) >= self._w(p.base)
                released |= selected
        if not batch and not released:
            return
        assert inherited & released == 0
        self.pools = old
        M = self._w(released)
        X = released | batch
        w = self._w(X)
        self.taken += M
        if not w:
            assert not inherited and not released
            if not self.zero:
                self.guard = (batch & -batch,self.now)
            self.zero |= batch
            return
        self.issued += w
        end = start+w
        if self.audit:
            self.events.append((X, start,w,1))
            if self.guard:
                self.archives.append((*self.guard,self.now))
        base = X | inherited | self.zero
        self.zero, self.guard = 0, None
        keep = []
        for p in self.pools:
            if p.end <= end:
                candidates.extend((File(p.main,p.end),*p.outside))
            else:
                keep.append(p)
        candidates.sort(key=lambda f: (f.due, f.mask & -f.mask))
        g, used, head, n = self._w(base), F(0), 0, 0
        assert g <= w+M and end-self.now <= g
        for f in candidates:
            assert self.now < f.due <= end
            value = self._w(f.mask)
            if used+value >= g:
                break
            head |= f.mask
            used += value
            n += 1
        keep.append(Pool(base,head,end,tuple(candidates[n:])))
        self.pools = keep
        if self.audit:
            after = self._snapshot()
            assert all(sum(m & ~n == 0 for n in after) == 1 for m in preexisting)
            assert len(after) <= len(preexisting) + int(bool(batch))

    def _snapshot(self):
        files = [p.main for p in self.pools]
        files.extend(f.mask for p in self.pools for f in p.outside)
        if self.zero:
            files.append(self.zero)
        return tuple(sorted(files))

    def _jump(self, stop):
        """Skip homogenous full renewals of one isolated group.

        A just-renewed single file must not acquire another pool before the
        next omitted renewal. The final omitted deadline is consequently
        strictly earlier than every outside event.
        """
        if self.zero or not self.pools:
            return False
        i = min(range(len(self.pools)), key=lambda j:self.pools[j].due)
        p = self.pools[i]
        if p.outside or p.head or p.end >= stop:
            return False
        period = self._w(p.base)
        n = -((p.end-stop)//period)
        other = min((q.due for j,q in enumerate(self.pools) if j != i),default=None)
        if other is not None:
            n = min(n,-((p.end-other)//period)-1)
        if n <= 0:
            return False
        if self.audit:
            self.events.append((p.base,p.end,period,n))
        self.skipped += n
        self.issued += n*period
        self.taken += n*period
        self.now = p.end+(n-1)*period
        self.pools[i] = Pool(p.base,0,p.end+n*period,())
        return True

    def step(self,t,batch,cover,weight):
        if self.now != t-1 or batch & self.universe:
            raise ValueError("nonconsecutive step or nonfresh input")
        self.universe |= batch
        for bit in bits(batch):
            self.weights[bit] = F(weight(bit))
        if self.audit:
            assert all(weight(b) == v for b,v in self.weights.items())
        self.initial += self._w(batch)
        self._activate(batch)
        while self.now < t:
            if self._jump(t):
                continue
            nxt = min((p.due for p in self.pools), default=F(t))
            assert self.now < nxt
            finish = min(nxt,F(t))
            if self.zero:
                self.zero_time += finish-self.now
            self.now = finish
            if finish < t:
                self._activate()
        out = self._snapshot()
        assert union(out) == self.universe
        assert sum(f.bit_count() for f in out) == self.universe.bit_count()
        self.build += sum((self._w(f) for f in set(out).difference(cover)),F(0))
        self.read += len(out)
        assert self.issued-self.taken == self.initial
        assert self.build+2*self.initial <= 4*self.issued
        assert self.read <= self.issued+self.zero_time
        if self.audit:
            self.timeline.append((self.universe,batch))
        return out

    def dual(self, rate=F(1,3)):
        """An interval-cover dual for the LF corollary, with a zero term."""
        assert self.audit
        y = [[self.weights[b] if batch&b else F(0) for b in bits(mask)]
             for mask,batch in self.timeline]
        for mask,s,w,n in self.events:
            end = s+w*n
            for i in range(int(s),min(len(y),-(-end//1))):
                dt = min(end,i+1)-max(s,i)
                for b in bits(mask):
                    y[i][b.bit_length()-1] += dt*self.weights[b]/w
        periods = self.archives.copy()
        if self.guard:
            periods.append((*self.guard,self.now))
        for b,s,end in periods:
            for i in range(int(s),min(len(y),-(-end//1))):
                y[i][b.bit_length()-1] += rate*(min(end,i+1)-max(s,i))
        assert self.issued + self.zero_time*rate <= sum(map(sum,y))
        return tuple(map(tuple,y))
