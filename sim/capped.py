"""Count-sensitive wrappers. See research/CAPS.md for models and proofs.

All identities are masks solely to interoperate with sim.run. In particular
the size of a Python integer is not part of the component-count bound.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as F
from math import ceil

from .model import members, union
from .deadline import Deadline


def _rank(m: int, d: int):
    """Suffix width in epoch 2^(dj) .. 2^(d(j+1))-1, with unknown horizon."""
    h = (m.bit_length()-1)//d
    index = m - (1 << (d*h)) + 1
    level = min(d-1, ((index & -index).bit_length()-1)//(h+1))
    return (1 << (level*(h+1))), level


def peak_bound(m: int, d: int):
    if not m:
        return 0
    if m < 0 or d < 1:
        raise ValueError()
    j = (m.bit_length()-1)//d
    return min(m,d*((1 << (j+2))-2))


class Rank:
    """An online chronology-only policy. A record is in at most d writes."""
    lift = False

    def __init__(self, depth=8):
        if type(depth) is not int or depth < 1:
            raise ValueError('depth must be a positive integer')
        self.d = depth
        self.m = 0
        self.files = []
        self.build = 0

    def step(self,t,batch,cover,weight):
        if batch:
            self.m += 1
            width,level = _rank(self.m,self.d)
            merged = batch
            room = width-1
            while room:
                length,old = self.files.pop()
                assert room >= length
                room -= length
                merged |= old
            self.files.append((width,merged))
            self.build += weight(merged)
            assert len(self.files) <= peak_bound(self.m,self.d)
        return tuple(mask for _,mask in self.files)


@dataclass(frozen=True,slots=True)
class _F:
    mask: int
    e: F


@dataclass(frozen=True,slots=True)
class _P:
    base: int
    prefix: int
    end: F
    outer: tuple[_F,...]

    def main(self):
        return _F(self.base|self.prefix,self.end)

    def due(self):
        return self.outer[0].e if self.outer else self.end


class SeparateFirst:
    """Static whole-file reference. Fresh files start without annexations.

    A service has duration 2w. All old events at a right endpoint settle
    before the next input. audit=True materializes a finite dual witness.
    """
    lift = False

    def __init__(self,*,audit=False):
        self.audit = audit
        self.pools = []
        self.initial = self.used = self.renewed = self.build = F(0)
        self.read = self.zero = self.moment = self.skipped = 0
        self.saved = {}
        self.events = []
        self.archives = []
        self.batches = []
        self.guard = None
        self.archive_time = F()

    def _cost(self,mask):
        return sum((self.saved[b] for b in members(mask)),F())

    def _clear_zero(self,s):
        if self.guard:
            self.archive_time += s-self.guard[1]
            if self.audit:
                self.archives.append((*self.guard,s))
            self.guard = None
        z = self.zero
        self.zero = 0
        return z

    def _arrive(self,s,batch):
        w = self._cost(batch)
        self.initial += w
        if w == 0:
            if not self.zero:
                self.guard = (batch & -batch,s)
            self.zero |= batch
        else:
            self.pools.append(_P(batch|self._clear_zero(s),0,s+2*w,()))
            if self.audit:
                self.events.append((batch,s,w,1))

    def _old(self,s):
        dormant,queue = [],[]
        release = inherit = 0
        start = s
        for p in self.pools:
            if p.due() > s:
                dormant.append(p)
                continue
            assert p.due() == s
            start = max(start,p.end)
            if p.end == s:
                release |= p.base|p.prefix|union(f.mask for f in p.outer)
            else:
                inherit |= p.base
                old = p.prefix
                for f in p.outer:
                    if f.e <= s:
                        old |= f.mask
                    else:
                        queue.append(f)
                assert self._cost(old) >= self._cost(p.base)
                release |= old
        w = self._cost(release)
        self.renewed += w
        assert w > 0
        if self.audit:
            self.events.append((release,start,w,1))
        end = start+2*w
        keep = []
        for p in dormant:
            if p.end <= end:
                queue.append(p.main())
                queue.extend(p.outer)
            else:
                keep.append(p)
        queue.sort(key=lambda f:(f.e,f.mask&-f.mask))
        base = release|inherit|self._clear_zero(s)
        g = self._cost(base)
        prefix = n = total = 0
        for f in queue:
            price = self._cost(f.mask)
            if total+price >= g:
                break
            total += price
            n += 1
            prefix |= f.mask
        assert 0 < end-s <= 2*g <= 4*w
        keep.append(_P(base,prefix,end,tuple(queue[n:])))
        self.pools = keep

    def _advance(self,s,limit):
        # Complete all ordinary renewals of the earliest isolated file for
        # which the resulting end is strictly below every competing wake.
        if self.zero:
            return False
        i = min(range(len(self.pools)),key=lambda j:self.pools[j].due())
        p = self.pools[i]
        if p.outer or p.prefix:
            return False
        w = self._cost(p.base)
        period = 2*w
        count = (limit-s)//period+1
        others = [q.due() for j,q in enumerate(self.pools) if j != i]
        if others:
            count = min(count,ceil((min(others)-s)/period)-1)
        if count <= 0:
            return False
        if self.audit:
            self.events.append((p.base,s,w,count))
        self.skipped += count
        self.renewed += count*w
        self.pools[i] = _P(p.base,0,s+period*count,())
        return True

    def step(self,t,batch,cover,weight):
        assert t == self.moment+1
        if self.audit:
            assert all(weight(b) == x for b,x in self.saved.items())
            self.batches.append(batch)
        if batch:
            for b in members(batch):
                self.saved[b] = F(weight(b))
            self._arrive(F(t-1),batch)
        while self.pools:
            s = min(p.due() for p in self.pools)
            if s > t:
                break
            if not self._advance(s,t):
                self._old(s)
        self.moment = t
        out = [p.main().mask for p in self.pools]
        out.extend(f.mask for p in self.pools for f in p.outer)
        if self.zero:
            out.append(self.zero)
        self.build += sum(self._cost(x) for x in set(out).difference(cover))
        self.read += len(out)
        assert self.build <= self.initial + 4*self.renewed
        return tuple(sorted(out))

    def dual(self):
        """Price each half-rate service, each birth and all archive time."""
        assert self.audit
        ys = []
        universe = 0
        for batch in self.batches:
            universe |= batch
            ys.append([self.saved[b] if b&batch else F() for b in members(universe)])
        duration = F()
        for mask,s,w,n in self.events:
            end = s+2*w*n
            for i in range(int(s),min(len(ys),ceil(end))):
                delta = min(i+1,end)-max(s,i)
                duration += delta
                for b in members(mask):
                    ys[i][b.bit_length()-1] += delta*self.saved[b]/(2*w)
        episodes = list(self.archives)
        if self.guard:
            episodes.append((*self.guard,len(ys)))
        z = F()
        for bit,s,end in episodes:
            z += end-s
            for i in range(int(s),ceil(end)):
                ys[i][bit.bit_length()-1] += min(i+1,end)-max(s,i)
        assert 2*self.renewed <= duration
        assert self.read <= duration+z
        assert sum(map(sum,ys)) == self.initial+duration/2+z
        return ys


class Capped:
    """Static LF. Competes at max(depth,8) with O(depth*m^(1/depth)) files."""
    lift = False

    def __init__(self,depth=8,*,audit=False):
        self.one = SeparateFirst(audit=audit)
        self.two = Rank(depth)
        self.prev = self.prev_rank = ()
        self.build = self.read = 0
        self.peak = self.ref_chosen = self.rank_chosen = 0
        self.audit = audit

    def step(self,t,batch,cover,weight):
        u = self.one.step(t,batch,self.prev,weight)
        v = self.two.step(t,batch,self.prev_rank,weight)
        price = lambda s:(weight(s),s.bit_count())
        def bill(new,old):
            add = set(new).difference(old)
            return sum(weight(s) for s in add),sum(s.bit_count() for s in add)
        x,y = bill(u,self.prev),bill(v,self.prev_rank)
        b,k = max(x,y)
        self.ref_chosen += int(x>y)
        self.rank_chosen += int(y>x)
        self.prev,self.prev_rank = u,v
        merged = batch
        sorted_files = sorted(cover,key=lambda s:(price(s),s))
        chosen = 0
        for s in sorted_files:
            if price(s|merged) > (b,k):
                break
            merged |= s
            chosen += 1
        out = sorted_files[chosen:]
        if merged:
            out.append(merged)
        assert len(out) <= 2*min(len(u),len(v))
        assert bill(out,cover) <= (b,k)
        if self.audit:
            for ref in (u,v):
                a = sorted(map(price,out),reverse=True)
                c = sorted(map(price,ref),reverse=True)
                wa = wc = (0,0)
                for j,z in enumerate(c):
                    wc = wc[0]+z[0],wc[1]+z[1]
                    for h in a[j*2:j*2+2]:
                        wa = wa[0]+h[0],wa[1]+h[1]
                    assert wa >= wc
        self.build += bill(out,cover)[0]
        self.read += len(out)
        self.peak = max(self.peak,len(out))
        assert self.build <= self.one.build + self.two.build-self.one.initial
        return tuple(sorted(out))


class Packed:
    """General (possibly decreasing) grouping of a virtual partition.

    A stale physical copy can remain until its last live responsibility
    expires. Newly packed files contain only current responsibilities.
    """
    lift = True

    def __init__(self, depth=2, reference=None,*,audit=False):
        self.ref = Deadline() if reference is None else reference
        if type(depth) is not int or depth < 1:
            raise ValueError("depth must be positive")
        self.d = depth
        self.audit = audit
        self.live = ()
        self.slots = []   # each epoch tree root has width and original file ids
        self.owner = {}
        self.build = self.ref_build = self.count = self.m = 0

    def step(self,t,batch,cover,weight):
        self.m += int(bool(batch))
        current = tuple(self.ref.step(t,batch,self.live,weight))
        if self.audit:
            assert sum(s.bit_count() for s in current)==union(current).bit_count()
        for s in set(self.live).difference(current):
            self.owner[s][1].remove(s)
            del self.owner[s]
        # Even empty groups remain accounting slots until the rank carry.
        for s in sorted(set(current).difference(self.live)):
            self.count += 1
            self.ref_build += weight(s)
            width,_ = _rank(self.count,self.d)
            rest,items = width-1,{s}
            while rest:
                n,record = self.slots.pop()
                assert n <= rest
                rest -= n
                items.update(record[1])
            record = [union(items),items]
            self.slots.append((width,record))
            for item in items:
                self.owner[item] = record
        self.live = current
        out = tuple(sorted(set(g[0] for _,g in self.slots if g[1])))
        self.build += sum(weight(s) for s in set(out).difference(cover))
        assert self.build <= self.d*self.ref_build
        assert len(out) <= min(peak_bound(self.count,self.d),len(current))
        assert self.count <= 2*self.m
        return out
