"""Joint suffix screen with decreasing maturity thresholds, exact proof logs."""
from fractions import Fraction as Q
from general_pool import GeneralPool, envelope, members, union, validate
from sim.general import Atom, Pool


class ResidualPool(Pool):
    def trigger(self,now,h):
        due = sum((f.mass for f in self.files if f.end<=now),Q(0))
        return now+h*due >= self.end

    def alarm(self,now,h):
        due = sum((f.mass for f in self.files if f.end<=now),Q(0))
        return self.end-h*due


class Strong(GeneralPool):
    kappa = Q(37,19)
    alpha = Q(127,735)
    h = Q(5,13)
    factor = Q(3645058,209475)

    def __init__(self,*,check=True):
        super().__init__(check=check)
        self.K = Q(0)
        self.segments = {}
        self.allocated = Q(0)
        self.pack_fee = Q(0)

    def screen(self):
        pending = super().screen()
        self.K = sum((a.mass for a in self.atoms if a.canceled),Q(0))
        assert self.kappa*self.P <= self.K+self.birth_weight*self.C
        assert self.K+self.C <= self.B0+self.P
        return pending

    def pack(self,p):
        assert not p.trigger(self.now,self.h)
        T = (p.end-self.now)/self.h
        p.files.sort(key=lambda f:(f.end,f.uid))
        m = Q(0)
        n = 0
        for f in p.files:
            candidate = m+f.mass
            if self.h*candidate >= p.end-max(self.now,f.end):
                break
            m = candidate
            n += 1
        self.allocated += T
        self.segments[p.owner.uid] = (self.now,T,m)
        if n>=2:
            before = self.paid
            sub = p.files[:n]
            new = self.make_file([a for f in sub for a in f.atoms],
                                 [b for f in sub for b in f.bundles])
            assert self.paid-before <= m == new.mass
            self.pack_fee += self.paid-before
            p.files[:n] = [new]
            self.stats["packs"] += 1
            self.stats["packed_bundle"] += bool(new.bundles)

    def flush(self,triggered,fresh):
        self.events += 1
        start = self.now
        taken = []
        for p in triggered:
            due = [f for f in p.files if f.end<=self.now]
            taken.extend(due)
            p.files = [f for f in p.files if f.end>self.now]
            if p.files:
                assert p.end-self.now <= self.h*sum(f.mass for f in due)
                start = max(start,p.end)
                self.stats["early_pools"] += 1
            else:
                self.pools.remove(p)
        m = sum((f.mass for f in taken),Q(0))
        self.retired += m
        for f in taken:
            for a in f.atoms:
                assert a.retire is None and a.end<=self.now
                a.retire,a.event = self.t,self.events
        x = union(f.duty for f in taken) | fresh
        w = self.c[x]
        v = start-self.now
        assert v <= self.h*m and (taken or fresh)
        if not w:
            self.M0 += m
            if x:
                assert not x&self.zero
                self.zero |= x
                assert not self.c[self.zero]
                self.archive = self.real[self.zero]
                self.zero_bit = x&-x
                self.last_zero_uid = len(self.atoms)
                self.grace_end = start
                self.stats["archive_growth"] += 1
            else:
                self.stats["ghost_releases"] += 1
            for p in triggered:
                if p.files:
                    self.pack(p)
                    self.stats["zero_resets"] += 1
            self.stats["zero_rounds"] += 1
            return
        self.W += w
        self.V += v
        end = start+self.alpha*w
        new = Atom(len(self.atoms),x,self.t,self.now,v,w,end,x&-x)
        for b in members(x):
            assert self.fences.get(b,0)<=start and self.clock.get(b,0)<=start
            self.clock[b] = end
        for b in members(self.u^self.zero):
            self.fences[b] = max(self.fences.get(b,0),end)
        self.atoms.append(new)
        files = [self.make_file([new],[])]
        files.extend(f for p in self.pools if p.end<=end for f in p.files)
        self.pools = [p for p in self.pools if p.end>end]
        pool = ResidualPool(new,files)
        self.pools.append(pool)
        if pool.trigger(self.now,self.h):
            self.stats["immediate"] += 1
        else:
            self.pack(pool)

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
        while self.now < self.t+1:
            act = [p for p in self.pools if p.trigger(self.now,self.h)]
            if act or fresh:
                old_count = len(self.files())+self.separate()
                if any(all(not f.atoms for f in p.files if f.end<=self.now) for p in act):
                    self.stats["packet_only_release"] += 1
                self.flush(act,fresh)
                assert len(self.files())+self.separate() <= old_count+bool(fresh)
                fresh = 0
                self.state(self.u,stable=False)
                continue
            self.state(self.u,stable=True)
            files = self.files()
            natural = min([Q(self.t+1)]+[f.end for f in files if f.end>self.now])
            stop = min([natural]+[p.alarm(self.now,self.h) for p in self.pools])
            assert stop>self.now
            if stop<natural:
                self.stats["residual_alarms"] += 1
            for p in self.pools:
                s,T,m = self.segments[p.owner.uid]
                assert m+(stop-s)/self.h <= T
            dt = stop-self.now
            self.master += dt*len(self.pools)
            self.areas += sum(max(0,min(a.end,stop)-self.now)
                              for f in files for a in f.atoms)
            self.virtual += dt*(len(files)+self.separate())
            if self.separate():
                bad = max(Q(0),min(stop,self.grace_end)-self.now)
                self.bad += bad
                self.good += dt-bad
                if bad:
                    self.stats["bad_intervals"] += 1
                if dt>bad:
                    self.stats["good_intervals"] += 1
                    self.free_intervals.append((self.t,self.now+bad,stop,self.zero_bit))
            elif self.zero:
                self.stats["archive_covered"] += 1
            if any(sum(f.end<=self.now for f in p.files)==2 for p in self.pools):
                self.stats["two_mature"] += 1
            self.now = stop
        cover = tuple(sorted({f.main for f in self.files() if f.main}
                             | ({self.archive} if self.separate() else set())))
        validate(cover,self.u)
        prev = self.path[-1] if self.path else ()
        self.build += sum(self.w[x] for x in cover if x not in prev)
        self.read += len(cover)
        self.path.append(cover)
        assert self.K+self.C <= self.B0+self.P
        assert (self.kappa-1)*self.P <= self.B0+(self.birth_weight-1)*self.C
        assert self.build <= self.paid <= self.W+self.P+self.pack_fee
        assert self.pack_fee+2*self.master <= self.allocated
        assert self.allocated <= (self.V+self.alpha*self.W)/self.h+self.M0
        assert self.M0+self.V/self.h <= self.W+self.P
        assert self.bad <= self.h*self.M0
        assert self.areas <= self.V+self.alpha*self.W
        assert self.read <= self.virtual <= self.areas+2*self.master+self.bad+self.good
        A = 2+self.alpha/self.h+self.h+self.alpha
        assert self.paid+self.virtual <= A*self.W+(2+self.h)*self.P+self.good
        self.stats["prefixes"] += 1
        return cover


class Weighted(Strong):
    """Higher reservation for the birth component. See weighted_general.md."""
    birth_weight = Q(13,8)
    kappa = Q(19,9)
    alpha = Q(5,26)
    h = Q(2,5)
    factor = Q(2992549,187200)


class Atomic(Weighted):
    """Per-atom suffix charges, including the stronger reserve upon cancellation."""
    atomic = True
    birth_weight = Q(27,14)
    kappa = Q(9,4)
    h = Q(5,12)
    alpha = Q(1,5)
    write_ratio = Q(216633,14000)
    factor = Q(929,60)


def run_tables(rows,*,check=True,policy=Strong):
    a = policy(check=check)
    for prices in rows:
        a.advance(prices)
    return a
