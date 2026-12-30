"""Skip exact translated periods of one, two, and three whole files.

FastDecaying has the same next_row(row) and next(batch) as Decaying.
All aggregate charges and every comparison column are still checked.
The event history lists contain only explicit transitions.
"""
from collections import Counter, deque
from dataclasses import replace
from math import ceil
from served import bits, union
from served_dynamic import Decaying


def relative(p,now):
    def key(f):
        return f.mask,f.end-now,tuple((x.item,x.start-now,x.end-now) for x in f.units)
    return (p.mode,p.wake-now,p.origin-now,p.chosen,p.pledged,p.credit,
            p.nominal,p.unpaid,tuple(map(key,p.files)))


def shift(p,by):
    def move(f):
        units = tuple(replace(z,start=z.start+by,end=z.end+by) for z in f.units)
        return replace(f,end=f.end+by,units=units)
    return replace(p,anchor=move(p.anchor),rest=list(map(move,p.rest)),
                   wake=p.wake+by,origin=p.origin+by)


class FastDecaying(Decaying):
    def __init__(self,*args,**kwargs):
        super().__init__(*args,**kwargs)
        self.fast = Counter()

    def event(self,source=None,batch=0):
        self.fast['explicit'] += 1
        super().event(source,batch)

    def size(self):
        return len(self.pools)+2*sum(len(p.files) for p in self.pools)+bool(self.pending)

    def snapshot(self,p):
        part = {i:self.duals[-1][i] for i in bits(union(p.files))}
        return self.now,self.H,self.built,self.free,self.stats.copy(),part

    def jump(self,p,observed,end):
        start,base,built,free,counts,part = observed
        q = self.now-start
        assert q>0 and p.origin==self.now
        n = (end-self.now)//q
        others = [r for r in self.pools if r is not p]
        if others:
            n = min(n,ceil((min(r.cap for r in others)-p.cap)/q)-1,
                    ceil((min(r.wake for r in others)-p.wake)/q)-1)
        if n<=0:
            return False
        paid = {i:self.duals[-1][i]-y for i,y in part.items()}
        amount = self.H-base
        # Pending zero charges cannot refer to records in the active pool.
        assert sum(paid.values())==amount>0
        elapsed = n*q
        initial = self.accounting()
        self.pools.remove(p)
        if self.pending:
            assert self.after and self.limit==p.wake
            self.limit += elapsed
        # Service in all other pools and the separate zero file may have
        # arbitrary positions, so integrate them once on the real interval.
        self.advance(self.now+elapsed)
        self.pools.append(shift(p,elapsed))
        self.H += n*amount
        self.S += n*amount
        self.built += n*(self.built-built)
        self.free += n*(self.free-free)
        self.area += elapsed*len(p.files)
        for i,x in paid.items():
            self.duals[-1][i] += n*x
        extras = self.stats-counts
        for k,x in extras.items():
            self.stats[k] += n*x
        self.fast['jumps'] += 1
        self.fast['skipped'] += n*extras['events']
        self.fast[f'period_{len(p.files)}'] += 1
        self.fast['pending'] += bool(self.pending)
        self.fast['external'] += bool(others)
        assert self.accounting()<=initial
        return True

    def run_until(self,end):
        previous = deque(maxlen=3)
        while self.pools:
            source = self.earliest()
            if source.wake>end:
                break
            self.advance(source.wake)
            old = self.size()
            self.event(source=source)
            assert self.size()<=old
            if self.size()<old:
                self.fast['structural'] += 1
                previous.clear()
                continue
            p = min(self.pools,key=lambda r:r.cap)
            assert p is self.pools[-1] and p.origin==self.now
            if len(p.files)>3:
                previous.clear()
                continue
            key = relative(p,self.now)
            old = next((s for k,s in previous if k==key),None)
            if old is not None:
                if self.jump(p,old,end):
                    previous.clear()
                    continue
            previous.append((key,self.snapshot(p)))
        self.advance(end)
        assert self.fast['explicit']+self.fast['skipped']==self.stats['events']


def run(rows):
    a = FastDecaying()
    return a,[a.next_row(row) for row in rows]
