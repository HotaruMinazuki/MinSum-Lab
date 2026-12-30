"""Exact scheduler with bounded event count, no audit history.

Use FastPrecursor.next_row(row) for a full nonincreasing-weight row, in order
of birth. Use FastPrecursor.next(batch) to append a batch at fixed weights.
Both use the dynamic shadow convention of precursor_dynamic.md.
"""
from collections import Counter
from fractions import Fraction as Q
from math import ceil
from precursor import File, Pool, Precursor, bits, union


def phase(pool):
    """State modulo common translation of all deadlines."""
    return (pool.overflow, bool(pool.group),
            tuple((f.mask,f.mass,pool.owner.end-f.end) for f in pool.files))


def shift(pool,x):
    def move(f):
        return File(f.mask,f.mass,f.end+x,f.packed)
    return Pool(move(pool.owner),move(pool.group) if pool.group else None,
                tuple(move(f) for f in pool.outside),pool.overflow)


class FastPrecursor:
    p = Precursor.p
    t = Precursor.t
    epsilon = Precursor.epsilon
    state = staticmethod(phase)
    translate = staticmethod(shift)

    def __init__(self):
        self.pools = []
        self.real = ()
        self.shadow = []
        self.clock = 0
        self.batch_count = 0
        self.stats = Counter()

    def weight(self,mask):
        return sum((self.real[j]+self.shadow[j] for j in bits(mask)),Q(0))

    def make(self,s,mask,end,parts):
        D = end-s
        owner = File(mask,self.weight(mask),end)
        parts.sort(key=lambda f:(f.end,f.mask))
        m = Q(0)
        k = 0
        for f in parts:
            if m+f.mass > self.t*D:
                break
            k += 1
            m += f.mass
        tail = tuple(parts[k:])
        if not k:
            return Pool(owner,None,tail,bool(tail))
        last = parts[k-1].end
        b = tail[0].end if tail else end
        due = last if m >= self.p*D else max(last,min(b,end-m))
        group = File(union(parts[:k]),m,due,1)
        return Pool(owner,group,tail,m < self.p*D and b < end-m)

    def issue(self,s,mask=0,trigger=None):
        """Return whether the event reduces the number of pools or files."""
        parts = []
        if trigger is None:
            end = s+self.weight(mask)
        else:
            self.pools.remove(trigger)
            if trigger.solo:
                mask = trigger.owner.mask
            else:
                if trigger.group:
                    mask |= trigger.group.mask
                if trigger.overflow:
                    mask |= trigger.outside[0].mask
                parts = [f for f in trigger.files if not f.mask & mask]
            end = trigger.owner.end+self.weight(mask)
        kept = []
        captured = False
        for p in self.pools:
            if p.owner.end <= end:
                captured = True
                parts.extend(p.files)
            else:
                kept.append(p)
        new = self.make(s,mask,end,parts)
        self.pools = kept+[new]
        changed = captured or (trigger is not None and len(new.files)<len(trigger.files))
        self.stats['events'] += 1
        if trigger is not None and changed:
            self.stats['structural'] += 1
        return changed

    def next(self,batch=()):
        return self.next_row(self.real+tuple(batch))

    def next_row(self,row):
        row = tuple(Q(x) for x in row)
        n = len(self.real)
        if (n>len(row) or any(x<0 for x in row)
                or any(x>y for x,y in zip(row,self.real))):
            raise ValueError("the row must preserve all prior items at nonincreasing weights")
        self.real = row
        s = Q(self.clock)
        stop = s+1
        if len(row)>n:
            self.batch_count += 1
            self.shadow.extend([Q(0)]*(len(row)-n))
            self.shadow[n] = self.epsilon / 2**self.batch_count
            self.issue(s,mask=((1 << len(row))-1)^((1 << n)-1))
        seen = {}
        while self.pools:
            a = min(self.pools,key=lambda pool:(pool.due,pool.owner.mask))
            if a.due > stop:
                break
            others = [p for p in self.pools if p is not a]
            if len(a.files)<=2 and all(a.owner.end < p.owner.end for p in others):
                key = self.state(a)
                if key in seen:
                    old_end, old_count = seen[key]
                    period = a.owner.end-old_end
                    assert period > 0
                    # s is the last event of the observed period. Cut strictly
                    # before all external ties, so normal ordering resolves them.
                    cycles = (stop-s)//period
                    if others:
                        bound1 = min(p.due for p in others)-s
                        bound2 = min(p.owner.end for p in others)-a.owner.end
                        cycles = min(cycles,ceil(bound1/period)-1,ceil(bound2/period)-1)
                    if cycles > 0:
                        delta = period*cycles
                        self.pools = others+[self.translate(a,delta)]
                        s += delta
                        self.stats['jumped_events'] += cycles*(self.stats['events']-old_count)
                        self.stats['pair_jumps' if len(a.files)==2 else 'solo_jumps'] += 1
                        seen.clear()
                        continue
                else:
                    seen[key] = (a.owner.end,self.stats['events'])
            s = a.due
            if self.issue(s,trigger=a):
                seen.clear()
        self.clock += 1
        self.stats['steps'] += 1
        return tuple(sorted(f.mask for a in self.pools for f in a.files))
