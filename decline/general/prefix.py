"""Deterministic General Min-Sum, including nonmonotone set prices.

See PREFIX.md. The reference code records individual service intervals, the
previous-sample comparison and the budgets of all open appointments.
"""
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as Q

from sim.general import envelope
from sim.model import union

RATE, EXTRA, FUND = Q(5329, 1000), Q(16, 25), Q(91, 25)
KAPPA, FLOOR = Q(29, 12), Q(1, 1000)
L = 1 + RATE + FUND + EXTRA
A = L / RATE
BUILD = 1 + A*(1+KAPPA) + (A+2)/(KAPPA-1)
READ = L + FLOOR*BUILD
assert FUND >= 3+EXTRA and (FUND-1)*(1+EXTRA) >= RATE-1
assert BUILD <= READ < Q(531, 50)


@dataclass(slots=True)
class Part:
    block: int
    issued: int       # input frame or -1 for an unissued block
    start: Q
    end: Q

    @property
    def size(self):
        return self.end-self.start


def size(parts):
    return sum((x.size for x in parts), Q(0))


def split(parts, now):
    mature, waiting = [], []
    for x in parts:
        if x.start < now:
            mature.append(Part(x.block, x.issued, x.start, min(x.end, now)))
        if x.end > now:
            waiting.append(Part(x.block, x.issued, max(now, x.start), x.end))
    return mature, waiting


@dataclass(slots=True)
class File:
    image: int
    end: Q
    parts: list

    def check(self, now):
        # Check the piecewise-linear reserve invariant at every knot.
        for t in {now, self.end, *(z for x in self.parts for z in (x.start, x.end) if z >= now)}:
            assert sum(max(0, x.end-max(t, x.start)) for x in self.parts) <= self.end-t


@dataclass(slots=True, eq=False)
class Pool:
    base: File
    rest: list
    wake: Q
    mode: str
    root: File | None
    start: Q
    bank: Q
    pending: Q
    packet: int = 0
    image: int = 0

    @property
    def files(self):
        return [self.base]+self.rest+([self.root] if self.root else [])

    @property
    def cap(self):
        return self.root.end if self.root else self.base.end

    def balance(self, now):
        return self.bank-(1+int(self.root is not None))*(now-self.start)

    def potential(self, now):
        balance = self.balance(now)
        assert balance >= (self.cap-now if self.root else 0)
        assert now <= self.wake <= min(f.end for f in self.files)
        return balance+self.base.end-now+sum(f.end-now for f in self.rest)


class Prefix:
    """Advance using a single price row indexed by subset masks."""

    def __init__(self, check=True, jumps=True):
        self.check, self.jumps = check, jumps
        self.pools = []
        self.stats = Counter()
        self.rows, self.floor_rows, self.crows, self.batches, self.actual = [], [], [], [], []
        self.snapshots, self.receipts = [], []
        self.now = self.H0 = self.H1 = self.late = self.loss = self.area = Q(0)
        self.B0 = self.P = self.retired = self.built = self.paid = Q(0)
        self.writes = self.reads = self.expired = Q(0)
        self.universe = 0

    @property
    def cost(self):
        return self.writes+self.reads

    def earliest(self):
        return min(self.pools, key=lambda p: (p.wake, -p.cap), default=None)

    def check_bank(self):
        phi = sum(p.potential(self.now) for p in self.pools)
        income = (L-EXTRA)*(self.H0+self.H1)+EXTRA*self.late
        assert self.late <= self.H1 and self.loss <= self.expired <= self.H0
        assert self.built+self.area+phi <= income+(RATE+EXTRA)*self.loss
        assert RATE*self.H0 <= self.B0+self.P
        assert KAPPA*self.P <= self.retired <= self.B0+self.P
        assert self.paid <= self.built+self.P

    def tick(self, to):
        assert self.now <= to
        self.area += (to-self.now)*sum(len(p.files)+1 for p in self.pools)
        self.now = to
        self.check_bank()

    def write(self, blocks, limit):
        duty = union(blocks)
        assert self.c[duty] <= limit
        self.paid += self.c[duty]
        return self.image[duty]

    def physical(self, parts, end):
        limit = RATE*size(parts)
        self.built += limit
        f = File(self.write((x.block for x in parts), limit), end, parts)
        f.check(self.now)
        return f

    def new(self, block):
        return Part(block, -1, self.now-self.c[block]/RATE, self.now)

    def issue(self, parts, start, late=False):
        result = []
        assert start >= self.now
        for x in parts:
            assert x.end <= self.now and x.size > 0
            if x.issued < 0:
                assert not late
                self.H0 += x.size
            else:
                self.receipts.append((x.block, x.issued, self.t, x.start, x.end))
                self.H1 += x.size
                if late:
                    self.late += x.size
            end = start+x.size
            result.append(Part(x.block, self.t, start, end))
            start = end
        return result, start

    def resize(self):
        held = {}
        for pool in self.pools:
            for f in pool.files:
                old = f.parts
                f.parts = []
                left = {x.block: self.c[x.block]/RATE for x in old}
                for b in left:
                    assert b not in held
                    held[b] = pool
                for x in sorted(old, key=lambda x: (x.block, x.start)):
                    keep = min(x.size, left[x.block])
                    if keep:
                        f.parts.append(Part(x.block, x.issued, x.start, x.start+keep))
                        left[x.block] -= keep
                    self.expired += x.size-keep
                assert not any(left.values())
        return held

    def screen(self, batch):
        held = self.resize()
        if batch:
            old = self.universe
            for first in self.batches:
                if not first:
                    continue
                suffix = old
                old ^= first
                ids = [b for b in held if not b & ~suffix]
                retire = sum(self.c[b] for b in ids)
                price = self.c[suffix]
                if retire <= KAPPA*price:
                    continue
                target = max((held[b] for b in ids), key=lambda p: p.cap)
                assert not target.packet & ~suffix
                self.stats['replace'] += bool(target.packet)
                self.stats['packets'] += 1
                self.stats['several_sources'] += len({held[b] for b in ids}) > 1
                self.P += price
                self.retired += retire
                self.expired += retire/RATE
                for b in ids:
                    del held[b]
                for p in self.pools:
                    for f in p.files:
                        f.parts = [x for x in f.parts if x.block in held]
                target.packet |= union(ids)
                target.image = self.write([target.packet], price)
                break
        self.snapshots.append(tuple(held))
        if batch and self.check:
            old = self.universe
            for first in self.batches:
                if first:
                    assert sum(self.c[b] for b in held if not b & ~old) <= KAPPA*self.c[old]
                    old ^= first

    def take(self, end):
        files, packets = [], []
        kept = []
        for p in self.pools:
            if p.cap > end:
                kept.append(p)
                continue
            p.potential(self.now)
            self.stats['take_'+p.mode] += 1
            files.extend(p.files)
            if p.packet:
                packets.append(p.packet)
        self.pools = kept
        return files, packets

    def arrange(self, base, rem, packets):
        s, e = self.now, base.end
        D = e-s
        assert D > 0
        A0 = U = Q(0)
        fresh, waiting = [], []
        E = e
        locked = 0

        def clear(incoming):
            # The old cap of each packet is at most E upon admission.
            # Release its first service here, even after the final crossing.
            nonlocal E, locked
            changed = False
            while True:
                for b in incoming:
                    plan, E = self.issue([self.new(b)], E)
                    fresh.extend(plan)
                    locked += 1
                    self.stats['released'] += 1
                more, incoming = self.take(E)
                if not more:
                    assert not incoming
                    return changed
                changed = True
                rem.extend(more)
                self.stats['packet_chain'] += bool(incoming)
                if not incoming:
                    return changed

        def lock(count):
            nonlocal A0, U, E, locked
            for f in rem[:count]:
                done, unpaid = split(f.parts, s)
                A0 += f.end-s
                U += size(unpaid)
                plan, E = self.issue(done, E)
                waiting.extend(unpaid)
                fresh.extend(plan)
                locked += 1
            del rem[:count]

        clear(packets)
        while True:
            rem.sort(key=lambda f: f.end)
            T = A0+EXTRA*U
            j = 0
            mode = 'gap'
            for f0 in rem:
                if e-T <= f0.end:
                    break
                _, later = split(f0.parts, s)
                cost = f0.end-s+EXTRA*size(later)
                if T+cost >= e-f0.end:
                    mode = 'cross'
                    break
                T += cost
                j += 1
            f = rem[j].end if mode == 'cross' else e-T
            assert s <= f <= e and T <= e-f <= T+(1+EXTRA)*(f-s)
            outer = self.earliest()
            if outer and outer.wake < f:
                h = outer.wake
                lock(sum(g.end <= h for g in rem))
                assert A0+EXTRA*U < e-h
                if clear([]):
                    self.stats['rescan'] += 1
                    assert all(g.end >= h for g in rem)
                    continue
                f, mode = h, 'sleep'
                assert outer.cap > E
            else:
                lock(j)
                before = locked
                clear([])
                self.stats['final_packet'] += locked > before
            break
        v, ell, c = e-f, f-s, E-e
        assert size(fresh) == c and size(waiting) == U <= A0
        assert (1+EXTRA)*U <= A0+EXTRA*U <= v
        assert all(f <= g.end <= E for g in rem)
        assert all(x.end <= f for x in waiting)
        root = None
        if locked:
            root = self.physical(waiting+fresh, E)
            bank = FUND*D+A0+(1+FUND)*c-RATE*U
            assert bank >= D+c+ell
            if mode != 'sleep':
                assert A0+EXTRA*U+(FUND-2)*ell >= v
            self.stats['partial'] += int(bool(c and U))
            self.stats['several_files'] += locked > 1
        else:
            bank = FUND*D
            assert mode == 'sleep' or f > s
            self.stats['empty_cross'] += mode == 'cross'
        self.stats[mode] += 1
        self.pools.append(Pool(base, rem, f, mode, root, s, bank, U))

    def roll(self, files, packets):
        s = self.now
        assert all(f.end == s for f in files)
        all_parts = [x for f in files for x in f.parts]+[self.new(b) for b in packets]
        self.stats['released'] += len(packets)
        if not all_parts:
            self.stats['remove'] += 1
            return
        plan, end = self.issue(all_parts, s)
        base = self.physical(plan, end)
        self.stats['roll'] += 1
        # A solitary renewal repeats until a frame or another appointment.
        # Before this cut no other pool can have an earlier cap. The
        # intervening complete service rotations use one continuous read.
        if self.jumps:
            m = end-s
            other = self.earliest()
            limit = min(self.t+1, other.wake) if other else self.t+1
            rounds = (limit-end)//m
            if rounds > 0:
                dt = rounds*m
                self.stats['jump'] += rounds
                self.H1 += dt
                self.receipts.append((plan[0].block, self.t, self.t, s, s+dt))
                self.area += 2*dt
                self.built += RATE*dt
                self.paid += rounds*self.c[union(x.block for x in plan)]
                self.tick(s+dt)
                base.end += dt
                base.parts = [Part(x.block, self.t, x.start+dt, x.end+dt) for x in plan]
        self.arrange(base, [], [])

    def settle(self, pool):
        f = self.now
        assert pool.wake == f and pool.mode != 'sleep'
        self.pools.remove(pool)
        base, rem = pool.base, pool.rest
        packets = [pool.packet] if pool.packet else []
        funds = pool.balance(f)
        if pool.root:
            ready, pending = split(pool.root.parts, f)
            w = size(ready)
            d = pool.pending-w
            assert d >= 0 and all(x.start >= base.end for x in pending)
            self.loss += d
            self.stats['fired_loss'] += d > 0
            assert funds+L*w+(RATE+EXTRA)*d >= (1+FUND)*(pool.cap-f+w)
            plan, end = self.issue(ready, pool.cap, late=True)
            if end > base.end:
                rem = [base]+rem
                base = File(pool.root.image, end, pending+plan)
                self.stats['kept_ghost'] += not base.parts
            else:
                assert not pool.root.parts
                self.stats['drop_ghost'] += 1
        else:
            assert funds >= FUND*(base.end-f)
        if base.end == f:
            files, extra = self.take(f)
            self.roll([base]+rem+files, packets+extra)
        else:
            self.arrange(base, rem, packets)

    def advance(self, prices):
        self.t = len(self.rows)
        raw, _, _ = envelope(prices, self.rows[-1] if self.rows else (), check=self.check)
        table = (Q(0),)+tuple(max(x, FLOOR) for x in raw[1:])
        _, self.c, self.image = envelope(table, check=False)
        self.rows.append(raw)
        self.floor_rows.append(table)
        self.crows.append(self.c)
        batch = self.universe ^ (len(raw)-1)
        assert self.now == self.t
        self.screen(batch)
        self.batches.append(batch)
        self.universe |= batch
        if batch:
            self.B0 += self.c[batch]
            plan, e = self.issue([self.new(batch)], self.now)
            self.arrange(self.physical(plan, e), [], [])
        self.check_bank()
        while self.pools:
            p = self.earliest()
            if p.wake > self.t+1:
                break
            self.tick(p.wake)
            self.settle(p)
            self.stats['events'] += 1
            self.check_bank()
        self.tick(Q(self.t+1))
        cover, seen = set(), 0
        for p in self.pools:
            assert not p.packet & seen and not p.packet & ~p.image
            seen |= p.packet
            cover.add(p.image)
            for f in p.files:
                f.check(self.now)
                cover.add(f.image)
                for b in {x.block for x in f.parts}:
                    assert not b & seen and not b & ~f.image
                    seen |= b
                    assert RATE*size(x for x in f.parts if x.block == b) == self.c[b]
        cover.discard(0)
        assert union(cover) == seen == self.universe
        prior = self.actual[-1] if self.actual else set()
        self.writes += sum(raw[b] for b in cover-prior)
        self.reads += len(cover)
        self.actual.append(frozenset(cover))
        assert self.reads <= self.area and self.writes <= self.paid
        assert self.cost <= (1+A)*(self.B0+self.P)+L*self.H1+self.P
        return tuple(sorted(cover))
