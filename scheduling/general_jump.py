"""Exact event skipping for dense set-price tables.

This adapter retains explicit (not skipped) history for the reference
assertions. Use check_weighted_general.py for a full, uncompressed proof log.
"""
from fractions import Fraction as Q
from math import ceil
from general_strong import Weighted, envelope, validate, members


def trigger_time(p):
    total = Q(0)
    out = p.end
    for f in sorted(p.files,key=lambda f:f.end):
        total += f.mass
        out = min(out,max(f.end,p.end-Weighted.h*total))
    return out


class JumpWeighted(Weighted):
    def jump(self,seen):
        if not self.pools:
            return
        p = min(self.pools,key=lambda a:a.end)
        k = len(p.files)
        if k>4:
            return
        if any(f.bundles or len(f.atoms)!=1 or f.atoms[0].canceled or
               f.atoms[0].issue!=self.t or f.atoms[0].uid<self.last_zero_uid
               for f in p.files):
            return
        key = (p.owner.mask,tuple(sorted((f.duty,f.main,f.mass,f.end-self.now,
                                          f.atoms[0].wait) for f in p.files)))
        if key not in seen:
            seen[key] = (self.now,self.W,self.V,self.events)
            return
        prev,oldW,oldV,events = seen[key]
        period = self.now-prev
        assert period > 0 and self.events>events
        others = [q for q in self.pools if q is not p]
        limit = Q(self.t+1)
        if others:
            limit = min(limit,min(map(trigger_time,others)))
        n = ceil((limit-self.now)/period)-1
        if others:
            cap = min(q.end for q in others)
            n = min(n,ceil((cap-p.end)/period)-1)
        if n<=0:
            return
        count = (self.events-events)*n
        delta = n*period
        spent = n*(self.W-oldW)
        self.W += spent
        self.retired += spent
        self.V += n*(self.V-oldV)
        self.files_created += count
        self.events += count
        self.now += delta
        for f in p.files:
            a, = f.atoms
            f.uid += count
            a.issued_at += delta
            a.end += delta
            for bit in members(a.mask):
                self.clock[bit] = a.end
        for bit in members(self.u^self.zero):
            self.fences[bit] = max(self.fences[bit],p.end)
        self.stats['jumped_events'] += count
        self.stats[f'jump_{k}'] += 1
        seen.clear()

    def advance(self,prices):
        self.w,self.c,self.real = envelope(prices,self.w,self.check)
        self.rows.append(self.w)
        self.crows.append(self.c)
        self.t += 1
        assert self.now==self.t
        old,self.u = self.u,len(self.w)-1
        self.batches.append(self.u^old)
        self.B0 += self.c[self.u^old]
        fresh = self.screen()
        seen = {}
        while self.now<self.t+1:
            act = [p for p in self.pools if p.trigger(self.now,self.h)]
            if act or fresh:
                size = len(self.pools)+len(self.files())
                self.flush(act,fresh)
                if fresh or len(self.pools)+len(self.files()) != size:
                    seen.clear()
                fresh = 0
                self.stats['explicit_events'] += 1
                self.state(self.u,stable=False)
                self.jump(seen)
                continue
            self.state(self.u,stable=True)
            stop = min([Q(self.t+1)]+list(map(trigger_time,self.pools)))
            assert stop>self.now
            self.now = stop
        cover = tuple(sorted({f.main for f in self.files() if f.main}
                             | ({self.archive} if self.separate() else set())))
        validate(cover,self.u)
        prev = self.path[-1] if self.path else ()
        self.build += sum(self.w[x] for x in cover if x not in prev)
        self.read += len(cover)
        self.path.append(cover)
        self.stats['prefixes'] += 1
        return cover
