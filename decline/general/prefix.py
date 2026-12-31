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
    crossing: Q = Q(0)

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

    # The original parameters and policy remain the default. The two
    # Boundary variants share the same event ordering and pool operations.
    rate, extra, fund, kappa = RATE, EXTRA, FUND, KAPPA
    grant, factor, floor = L, A, FLOOR
    use_boundary = False
    reserve_units = False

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
        self.boundary = self.boundary_loss = Q(0)
        self.advanced = Q(0)

    @property
    def cost(self):
        return self.writes+self.reads

    def earliest(self):
        return min(self.pools, key=lambda p: (p.wake, -p.cap), default=None)

    def check_bank(self):
        phi = sum(p.potential(self.now) for p in self.pools)
        income = (self.grant-self.extra)*(self.H0+self.H1)+self.extra*self.late
        income += self.extra*(self.boundary+self.boundary_loss)
        assert self.late+self.boundary <= self.H1
        assert self.loss+self.boundary_loss <= self.expired <= self.H0
        assert self.built+self.area+phi <= income+(self.rate+self.extra)*self.loss
        assert self.rate*self.H0 <= self.B0+self.P
        assert self.kappa*self.P <= self.retired <= self.B0+self.P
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
        limit = self.rate*size(parts)
        self.built += limit
        f = File(self.write((x.block for x in parts), limit), end, parts)
        f.check(self.now)
        return f

    def new(self, block):
        return Part(block, -1, self.now-self.c[block]/self.rate, self.now)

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
                left = {x.block: self.c[x.block]/self.rate for x in old}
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
                if retire <= self.kappa*price:
                    continue
                target = max((held[b] for b in ids), key=lambda p: p.cap)
                assert not target.packet & ~suffix
                self.stats['replace'] += bool(target.packet)
                self.stats['packets'] += 1
                self.stats['several_sources'] += len({held[b] for b in ids}) > 1
                self.P += price
                self.retired += retire
                self.expired += retire/self.rate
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
                    assert sum(self.c[b] for b in held if not b & ~old) <= self.kappa*self.c[old]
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

    def scan_amount(self, span, pending):
        if self.reserve_units:
            return (1+self.extra)*pending
        return span+self.extra*pending

    def absorb_edge(self, gap, span, pending):
        """Whether to lock the crossing file at its current deadline."""
        return False

    def arrange(self, base, rem, packets):
        s, e = self.now, base.end
        D = e-s
        assert D > 0
        A0 = U = draw = Q(0)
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
            nonlocal A0, U, E, locked, draw
            for f in rem[:count]:
                done, unpaid = split(f.parts, s)
                A0 += f.end-s
                pending = size(unpaid)
                U += pending
                if self.reserve_units:
                    claim = max(Q(0), (1+self.extra)*pending-(f.end-s))
                    draw += claim
                    self.stats['pending_draws'] += int(claim > 0)
                    self.stats['pending_without_draw'] += int(pending > 0 and not claim)
                plan, E = self.issue(done, E)
                waiting.extend(unpaid)
                fresh.extend(plan)
                locked += 1
            del rem[:count]

        clear(packets)
        while True:
            rem.sort(key=lambda f: f.end)
            T = self.scan_amount(A0, U)
            j = 0
            mode = 'gap'
            for f0 in rem:
                if e-T <= f0.end:
                    break
                _, later = split(f0.parts, s)
                cost = self.scan_amount(f0.end-s, size(later))
                if T+cost >= e-f0.end:
                    mode = 'cross'
                    break
                T += cost
                j += 1
            f = rem[j].end if mode == 'cross' else e-T
            assert s <= f <= e and T <= e-f <= T+(1+self.extra)*(f-s)
            outer = self.earliest()
            if outer and outer.wake < f:
                h = outer.wake
                lock(sum(g.end <= h for g in rem))
                assert self.scan_amount(A0, U) < e-h
                if clear([]):
                    self.stats['rescan'] += 1
                    assert all(g.end >= h for g in rem)
                    continue
                f, mode = h, 'sleep'
                assert outer.cap > E
            else:
                if mode == 'cross':
                    edge = size(split(rem[j].parts, s)[1])
                    if self.absorb_edge(e-f-T, f-s, edge):
                        mode = 'absorb'
                        j += 1
                lock(j)
                before = locked
                clear([])
                self.stats['final_packet'] += locked > before
            break
        v, ell, c = e-f, f-s, E-e
        assert size(fresh) == c and size(waiting) == U <= A0
        if mode == 'absorb':
            short = (1+self.extra)*U-v
            assert 0 <= short <= min(edge, (3-self.fund)*ell)
            assert (self.fund-1)*short <= (self.fund-2)*ell
        else:
            assert (1+self.extra)*U <= self.scan_amount(A0, U) <= v
        assert all(f <= g.end <= E for g in rem)
        assert all(x.end <= f for x in waiting)
        root = None
        crossing = Q(0)
        if locked:
            root = self.physical(waiting+fresh, E)
            bank = self.fund*D+A0+(1+self.fund)*c-self.rate*U+draw
            self.advanced += draw
            if self.reserve_units:
                assert A0+draw >= (1+self.extra)*U
                self.stats['takeover_needs_draw'] += int(bank-draw < D+c+ell)
            assert bank >= D+c+ell
            if self.use_boundary and mode == 'cross':
                assert rem and rem[0].end == f
                crossing = size(split(rem[0].parts, s)[1])
                self.stats["crossing_reserve"] += int(crossing > 0)
                self.stats["reserve_needed"] += int(self.scan_amount(A0, U)+(self.fund-2)*ell < v)
            if mode != 'sleep':
                if self.reserve_units:
                    assert (1+self.extra)*(U+crossing) >= v
                else:
                    assert A0+self.extra*(U+crossing)+(self.fund-2)*ell >= v
            self.stats['partial'] += int(bool(c and U))
            self.stats['several_files'] += locked > 1
        else:
            bank = self.fund*D
            assert mode == 'sleep' or f > s
            self.stats['empty_cross'] += mode == 'cross'
        self.stats[mode] += 1
        self.pools.append(Pool(base, rem, f, mode, root, s, bank, U, crossing=crossing))

    def roll(self, files, packets):
        s = self.now
        assert all(f.end == s for f in files)
        all_parts = [x for f in files for x in f.parts]+[self.new(b) for b in packets]
        self.stats['released'] += len(packets)
        if not all_parts:
            self.stats['remove'] += 1
            return
        plan, end = self.issue(all_parts, s)
        before = self.paid
        base = self.physical(plan, end)
        unit_cost = self.paid-before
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
                self.built += self.rate*dt
                self.paid += rounds*unit_cost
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
        previous_regular = self.H1-self.late
        due = Q(0)
        if pool.crossing:
            assert pool.root and rem and rem[0].end == f
            due = min(pool.crossing, size(rem[0].parts))
            self.boundary += due
            self.boundary_loss += pool.crossing-due
            if self.reserve_units:
                amount = max(Q(0), (1+self.extra)*pool.crossing-(f-pool.start))
                self.advanced += amount
                funds += amount
                self.stats['edge_draws'] += int(amount > 0)
            else:
                funds += self.extra*pool.crossing
            self.stats["boundary_paid"] += int(due > 0)
            self.stats["boundary_expired"] += int(pool.crossing > due)
        if pool.root:
            ready, pending = split(pool.root.parts, f)
            w = size(ready)
            d = pool.pending-w
            assert d >= 0 and all(x.start >= base.end for x in pending)
            self.loss += d
            self.stats['fired_loss'] += d > 0
            bonus = 0 if self.reserve_units else self.extra
            assert (funds+(self.grant-self.extra+bonus)*w+(self.rate+bonus)*d
                    >= (1+self.fund)*(pool.cap-f+w))
            plan, end = self.issue(ready, pool.cap, late=True)
            if end > base.end:
                rem = [base]+rem
                base = File(pool.root.image, end, pending+plan)
                self.stats['kept_ghost'] += not base.parts
            else:
                assert not pool.root.parts
                self.stats['drop_ghost'] += 1
        else:
            assert funds >= self.fund*(base.end-f)
        if base.end == f:
            files, extra = self.take(f)
            self.roll([base]+rem+files, packets+extra)
        else:
            self.arrange(base, rem, packets)
        # All surviving mass of the skipped file is due immediately.
        assert self.H1-self.late >= previous_regular+due

    def advance(self, prices):
        self.t = len(self.rows)
        raw, _, _ = envelope(prices, self.rows[-1] if self.rows else (), check=self.check)
        table = (Q(0),)+tuple(max(x, self.floor) for x in raw[1:])
        _, self.c, self.image = envelope(table, check=False)
        self.rows.append(raw)
        self.floor_rows.append(table)
        self.crows.append(self.c)
        batch = self.universe ^ (len(raw)-1)
        assert self.now == self.t
        self.screen(batch)
        cover = self.finish_frame(batch)
        prior = self.actual[-1] if self.actual else set()
        self.writes += sum(raw[b] for b in cover-prior)
        self.actual.append(frozenset(cover))
        assert self.writes <= self.paid
        return tuple(sorted(cover))

    def jump_cycle(self, pool):
        # A serial queue with one file due at a time. Require a canonical
        # state and no changes in prices, holders or images during the jump.
        if (pool.packet or pool.start != self.now or pool.mode == 'sleep'
                or not pool.root or pool.pending):
            return
        s, e, end = self.now, pool.base.end, pool.cap
        queue = pool.rest+[pool.base, pool.root]
        if not s < e < end or pool.wake != queue[0].end:
            return
        period = end-s
        limit = min([self.t+1]+[p.wake for p in self.pools if p is not pool])
        rounds = (limit-end)//period-1  # exclude all contacts and frame changes
        if rounds <= 0:
            return
        left = s
        lengths = []
        for f in queue:
            if f.end <= left:
                return
            lengths.append(f.end-left)
            for x in f.parts:
                if x.issued != self.t or x.start != left:
                    return
                left = x.end
            if left != f.end:
                return
        if len(queue) == 2:
            if pool.mode != 'gap' or pool.crossing:
                return
        else:
            if pool.mode != 'cross' or pool.crossing != lengths[0]:
                return
            for j, m in enumerate(lengths):
                gap = period-lengths[j-1]-m
                if (1+self.extra)*m < gap or self.absorb_edge(gap, m, m):
                    return
        if pool.bank != self.fund*(e-s)+(1+self.fund)*(end-e):
            return
        # An inherited base may still have a stale physical superset.
        old = self.paid
        for f in queue:
            image = self.write((x.block for x in f.parts), self.rate*size(f.parts))
            if f.image != image:
                self.paid = old
                return
        self.paid = old+rounds*(self.paid-old)
        dt = rounds*period
        self.H1 += dt
        if pool.crossing:
            self.boundary += dt
            if self.reserve_units:
                self.advanced += self.extra*dt
        self.receipts.append((queue[0].parts[0].block, self.t, self.t, s, s+dt))
        self.built += self.rate*dt
        self.area += dt*sum(len(p.files)+1 for p in self.pools)
        for f in queue:
            f.end += dt
            f.parts = [Part(x.block, self.t, x.start+dt, x.end+dt) for x in f.parts]
        pool.start += dt
        pool.wake += dt
        self.now += dt
        self.stats['cycles_'+str(len(queue))] += rounds
        self.check_bank()

    def finish_frame(self, batch):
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
            if self.jumps and self.use_boundary:
                self.jump_cycle(p)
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
                    assert self.rate*size(x for x in f.parts if x.block == b) == self.c[b]
        cover.discard(0)
        assert union(cover) == seen == self.universe
        self.reads += len(cover)
        assert self.reads <= self.area
        assert self.paid+self.reads <= (1+self.factor)*(self.B0+self.P)+self.grant*self.H1+self.P
        return cover
