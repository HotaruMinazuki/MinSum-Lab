"""General subadditive prices, independent packet per pool, joint birth screen.

Uses the same exact envelope, event primitive and model as sim.general.
Every marked packet is a separate, already-mature file. It may have no atom.
"""
from fractions import Fraction as Q
from pathlib import Path
import sys
sys.dont_write_bytecode = True
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from sim.general import General, File, envelope
from sim.model import members, union, validate


class PacketFile(File):
    @property
    def end(self):
        return max((a.end for a in self.atoms),default=Q(0))


class GeneralPool(General):
    kappa = Q(14,5)
    alpha = Q(5,28)
    h = Q(4,11)
    birth_weight = Q(1)
    atomic = False
    factor = Q(12173,330)

    def __init__(self,*,check=True):
        super().__init__(check=check)
        self.special = {}
        self.C = Q(0)
        self.last_zero_uid = 0
        self.zero_bit = 0
        self.grace_end = self.bad = self.good = Q(0)
        self.free_intervals = []

    def make_file(self,atoms,bundles):
        self.files_created += 1
        x = union(a.mask for a in atoms if not a.canceled) | union(s for s,_ in bundles)
        full = x | self.zero
        assert self.c[full] == self.c[x]
        self.paid += self.c[full]
        f = PacketFile(self.files_created,atoms,bundles,self.real[full])
        assert self.c[x] <= f.mass
        if not atoms:
            self.stats["bundle_only_files"] += 1
        return f

    def screen(self):
        fresh = self.batches[-1]
        birth = self.c[fresh]
        pending = fresh
        def candidate(atoms):
            if self.atomic:
                return sum((self.c[a.mask] for a in atoms),Q(0))
            return self.c[union(a.mask for a in atoms)]
        reserve = self.birth_weight
        for suffix in self.suffixes():
            selected = [(f,p,f.eligible(suffix)) for p in self.pools for f in p.files]
            selected = [(f,p,es) for f,p,es in selected if es]
            subtotal = sum(candidate(es) for _,_,es in selected)
            price = self.c[suffix]
            if self.birth_weight*birth+subtotal <= self.kappa*price:
                continue
            assert selected and price > 0
            _,holder,_ = max(selected,key=lambda q:(q[1].end,q[0].uid))
            chosen = [a for _,_,es in selected for a in es]
            assert subtotal <= sum(a.mass for a in chosen)
            x = union(a.mask for a in chosen) | fresh
            for a in chosen:
                a.canceled = True
            for bit in members(x):
                assert self.fences.get(bit,0) <= holder.end
                self.fences.setdefault(bit,Q(0))
            prior = self.special.get(holder.owner.uid)
            packs = [(x,price)]
            if prior in holder.files:
                assert not prior.atoms and not prior.start_suffix & ~suffix
                holder.files.remove(prior)
                packs.extend(prior.bundles)
                self.stats["replaced_packet"] += 1
            f = self.make_file([],packs)
            assert not f.duty & ~suffix and self.c[f.duty] <= price
            f.start_suffix = suffix
            holder.files.append(f)
            self.special[holder.owner.uid] = f
            self.P += price
            self.C += birth
            self.stats["cancellations"] += 1
            self.stats["canceled_births"] += bool(fresh)
            self.stats["canceled_atoms"] += len(chosen)
            self.stats["canceled_while_live"] += sum(a.end>self.now for a in chosen)
            pending = 0
            if self.atomic:
                reserve = self.kappa
            break
        assert self.kappa*self.P <= self.W+self.birth_weight*self.C
        files = self.files()
        for s in self.suffixes():
            assert reserve*birth+sum(candidate(f.eligible(s))
                             for f in files) <= self.kappa*self.c[s]
        self.snapshots.append({a.uid:f.uid for f in files for a in f.atoms if not a.canceled})
        self.state(self.u^pending,stable=False)
        return pending

    def separate(self):
        return bool(self.zero) and not any(
            a.uid>=self.last_zero_uid for f in self.files() for a in f.atoms)

    def flush(self,triggered,fresh):
        horizon = max([self.now]+[p.end for p in triggered])
        before = self.zero
        M = self.M0
        super().flush(triggered,fresh)
        growth = self.zero^before
        if growth:
            self.stats['archive_growth'] += 1
            self.zero_bit = growth & -growth
            self.last_zero_uid = len(self.atoms)
            self.grace_end = horizon
            assert horizon-self.now <= self.h*(self.M0-M)

    def state(self,universe,*,stable):
        super().state(universe,stable=False)
        if self.zero:
            for f in self.files():
                if any(a.uid>=self.last_zero_uid for a in f.atoms):
                    assert not self.zero & ~f.main
        for p in self.pools:
            if stable:
                assert not p.trigger(self.now,self.h)
                slot = self.special.get(p.owner.uid)
                assert sum(f.end<=self.now and f is not slot for f in p.files) <= 1
                assert sum(f.end<=self.now for f in p.files) <= 2
        if stable:
            active = sum(a.end>self.now for f in self.files() for a in f.atoms)
            assert len(self.files()) <= active+2*len(self.pools)

    def advance(self,prices):
        self.w,self.c,self.real = envelope(prices,self.w,self.check)
        self.rows.append(self.w)
        self.crows.append(self.c)
        self.t += 1
        assert self.now == self.t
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
            stop = min([Q(self.t+1)]+[f.end for f in files if f.end>self.now])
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
        assert self.build <= self.paid <= (2+self.alpha/self.h)*self.W+2*self.P
        assert self.M0+self.V/self.h <= self.W+self.P
        assert self.master <= self.alpha*self.W
        assert self.areas <= self.V+self.alpha*self.W
        assert self.bad <= self.h*self.M0
        assert self.read <= self.virtual <= self.areas+2*self.master+self.bad+self.good
        assert self.virtual <= self.h*(self.W+self.P)+3*self.alpha*self.W+self.good
        self.stats["prefixes"] += 1
        return cover


def run_tables(rows,*,check=True):
    a = GeneralPool(check=check)
    for prices in rows:
        a.advance(prices)
    return a
