"""Exact online deadline pools for arbitrary additive non-increasing weights.

step() also implements sim.model.Policy. Pass global additive weights, never
a key-local LSM cost oracle. An optional certificate is constructed from the
realized activations, and never enters scheduling. All arithmetic is rational.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as F
from typing import Callable, Iterable


def bits(mask: int):
    while mask:
        bit = mask & -mask
        yield bit
        mask -= bit


def exact(x):
    if isinstance(x, float):
        raise TypeError("use exact integers or fractions")
    x = F(x)
    if x < 0:
        raise ValueError("negative record weight")
    return x


def total_mask(masks):
    answer = 0
    for mask in masks:
        assert mask > 0 and answer & mask == 0
        answer |= mask
    return answer


@dataclass(frozen=True, slots=True)
class Parameters:
    wait: F = F(7, 10)
    serve: F = F(1)

    def __post_init__(self):
        for name in ("wait", "serve"):
            value = exact(getattr(self, name))
            if not value:
                raise ValueError("time coefficients must be positive")
            object.__setattr__(self, name, value)

    @property
    def c(self):
        return 2 + self.serve / self.wait + 2 * (self.wait + self.serve)

    @property
    def bound(self):
        return max(self.c, self.c / self.serve)


@dataclass(frozen=True, slots=True)
class Atom:
    mask: int
    start: F
    old: F
    mass: F
    begin: F
    end: F
    rank: int
    left: int

    def move(self, n: int) -> Atom:
        """n future identical renewals of an isolated, unchanged atom."""
        assert self.old == self.mass and n >= 0
        dt = (self.end - self.start)*n
        return Atom(self.mask, self.start+dt, self.old, self.mass,
                    self.begin+dt, self.end+dt, self.rank+n, self.left)


@dataclass(frozen=True, slots=True)
class Block:
    mask: int
    mass: F
    end: F
    serial: int
    # The atom with greatest deadline witnesses that the block is not ripe.
    # Proof mode records all atom histories separately.
    @classmethod
    def singleton(cls, a: Atom, serial: int):
        return cls(a.mask, a.mass, a.end, serial)


@dataclass(slots=True)
class Pool:
    owner: Atom
    threshold: F
    blocks: list[Block]


@dataclass(slots=True)
class Accounting:
    initial: F = F(0)
    absorbed_drop: F = F(0)
    activation_mass: F = F(0)
    prefixes: F = F(0)
    repairs: F = F(0)
    lifetimes: F = F(0)
    reads: int = 0
    writes: F = F(0)
    guard_paid: F = F(0)
    guard_dual: F = F(0)
    universe_steps: int = 0
    activations: int = 0
    skipped: int = 0
    positive_drops: int = 0
    vanished: int = 0
    overflow: int = 0
    synchronous: int = 0
    chained: int = 0
    merges: int = 0
    repairs_count: int = 0

    @property
    def cost(self):
        return self.reads+self.writes


class DeadlinePools:
    """One step at a time. Runtime does not depend on the future horizon.

    In audit mode, save input rows and activation runs so that the separate
    certificate checker can reconstruct every dual coordinate. Otherwise
    no past rows or event log are retained.
    """

    lift = True

    def __init__(self, params: Parameters = Parameters(), *,
                 audit: bool = False, fast: bool = True):
        self.p = params
        self.audit = audit
        self.fast = fast
        self.pools: list[Pool] = []
        self.zero = self.universe = self.rank = self.t = self.serial = 0
        self.now = F(0)
        self.book = Accounting()
        self.history: list[tuple[Atom, int]] = []
        self.rows: list[tuple[F, ...]] = []
        self.birth: dict[int, int] = {}
        self.guard: tuple[int, F, F] | None = None
        self.past_guards: list[tuple[int, F, F, F]] = []
        self.weight: Callable[[int], F] | None = None

    def _weight(self, mask):
        return exact(self.weight(mask))

    def _pack(self, p: Pool, repair=False):
        """Pack the longest deadline prefix strictly below the threshold."""
        p.blocks.sort(key=lambda b: (b.end, b.serial))
        mass, n = F(0), 0
        for b in p.blocks:
            if mass+b.mass >= p.threshold:
                break
            mass += b.mass
            n += 1
        if n >= 2:
            mask = total_mask(b.mask for b in p.blocks[:n])
            fee = self._weight(mask)
            assert fee <= mass < p.threshold
            if repair:
                self.book.repairs += fee
                self.book.repairs_count += 1
            else:
                self.book.prefixes += fee
            self.book.merges += 1
            self.serial += 1
            p.blocks[:n] = [Block(mask, mass, p.blocks[n-1].end, self.serial)]

    def _create(self, mask: int, old: F, remnants=(), fresh=F(0)):
        """Activate new input or a union of mature physical blocks."""
        assert mask
        mass = self._weight(mask)
        assert 0 <= mass <= old+fresh
        q = self.book
        q.absorbed_drop += old+fresh-mass
        assert q.absorbed_drop <= q.initial
        if mass == 0:
            assert self.zero & mask == 0
            if not self.zero:
                # The latest birth in the selected material works even if it
                # is itself an older marker. At a fresh zero batch old=0.
                self.guard = (1 << (mask.bit_length()-1), self.now,
                              self.now+self.p.wait*old)
            self.zero |= mask
            q.vanished += int(old > 0)
            before = q.repairs
            for p in remnants:
                self._pack(p, repair=True)
            assert q.repairs-before <= old
            return

        if self.zero:
            if self.audit:
                self.past_guards.append((*self.guard, self.now))
            mask |= self.zero
            self.zero = 0
            self.guard = None
        q.positive_drops += int(mass < old+fresh)
        begin = self.now + self.p.wait*old
        end = begin + self.p.serve*mass
        self.rank += 1
        left = (min(self.birth[b] for b in bits(mask) if self._weight(b) > 0)
                if self.audit else 0)
        a = Atom(mask, self.now, old, mass, begin, end, self.rank, left)
        q.activation_mass += mass
        q.lifetimes += end-self.now
        q.activations += 1
        if self.audit:
            self.history.append((a, 1))

        # If an overflowing pool still has members, it is guaranteed to move.
        assert all(p.owner.end <= begin for p in remnants)
        self.serial += 1
        new = Pool(a, (end-self.now)/self.p.wait, [Block.singleton(a, self.serial)])
        survivors = []
        for p in self.pools:
            if p.owner.end <= end:
                new.blocks.extend(p.blocks)
            else:
                survivors.append(p)
        if sum(b.mass for b in new.blocks if b.end <= self.now) < new.threshold:
            self._pack(new)
        survivors.append(new)
        self.pools = survivors

    def _drain(self, batch=0, batch_weight=F(0)):
        """Process all simultaneous triggers and all resulting cascades."""
        cascade = 0
        while True:
            chosen, surviving, leftovers = [], [], []
            count = 0
            for p in self.pools:
                ripe = [b for b in p.blocks if b.end <= self.now]
                take = sum((b.mass for b in ripe), F(0))
                if p.owner.end > self.now and take < p.threshold:
                    surviving.append(p)
                    continue
                count += 1
                assert take > 0
                chosen.extend(ripe)
                p.blocks = [b for b in p.blocks if b.end > self.now]
                if p.blocks:
                    assert take >= p.threshold and p.owner.end > self.now
                    self.book.overflow += 1
                    surviving.append(p)
                    leftovers.append(p)
            if not chosen and not batch:
                return
            self.pools = surviving
            self.book.synchronous += int(count > 1)
            self.book.chained += int(cascade > 0)
            cascade += 1
            self._create(batch | total_mask(b.mask for b in chosen),
                         sum((b.mass for b in chosen), F(0)), leftovers, batch_weight)
            batch, batch_weight = 0, F(0)

    def _check(self, left_limit=False):
        seen = self.zero
        orig = F(0)
        assert self._weight(self.zero) == 0
        for p in self.pools:
            assert p.owner.end > self.now or (left_limit and p.owner.end == self.now)
            assert p.threshold == (p.owner.end-p.owner.start)/self.p.wait
            assert any((b.mask & p.owner.mask) == p.owner.mask
                       and b.end == p.owner.end for b in p.blocks)
            ripe = [b for b in p.blocks if b.end < self.now or
                    (b.end == self.now and not left_limit)]
            assert len(ripe) <= 1 and sum(b.mass for b in ripe) < p.threshold
            for b in p.blocks:
                assert b.end <= p.owner.end
                assert self._weight(b.mask) <= b.mass
                assert not (seen & b.mask)
                seen |= b.mask
                orig += b.mass
        assert seen == self.universe
        assert orig+self.book.absorbed_drop == self.book.initial

    def _jump(self, stop: F) -> bool:
        """Skip renewals before the next outside event or deadline transfer.

        A new isolated owner is identical if the singleton's stored weight
        equals its present weight. To avoid an early transfer, require the
        *resulting* deadline to precede every other pending block event.
        An event at the step end belongs to the next step.
        """
        if not self.fast or not self.pools or self.zero:
            return False
        p = min(self.pools, key=lambda pool: pool.owner.end)
        a = p.owner
        if len(p.blocks) != 1 or a.mask != p.blocks[0].mask:
            return False
        if a.old != a.mass or self._weight(a.mask) != a.mass:
            return False
        period = a.end-a.start
        n = -((a.start-stop)//period)-1
        if n <= 0:
            return False
        other = min((b.end for pool in self.pools if pool is not p
                     for b in pool.blocks if b.end > self.now), default=None)
        if other is not None:
            # Need a.end+n*period < other, not <=, since ties transfer pools.
            n = min(n, -((a.end-other)//period)-1)
        if n <= 0:
            return False
        if self.audit:
            self.history.append((Atom(a.mask, a.end, a.mass, a.mass,
                                      a.begin+period, a.end+period, self.rank+1, a.left), n))
        q = self.book
        q.activation_mass += n*a.mass
        q.lifetimes += n*period
        q.activations += n
        q.skipped += n
        self.rank += n
        last = a.move(n)
        p.owner = Atom(last.mask, last.start, last.old, last.mass,
                       last.begin, last.end, self.rank, last.left)
        self.serial += n
        p.blocks = [Block.singleton(p.owner, self.serial)]
        self.now = last.start
        return True

    def step(self, t, batch, cover, weight):
        if t != self.t+1 or self.now != t-1:
            raise ValueError("steps must be consecutive and start at 1")
        if batch & self.universe or batch < 0:
            raise ValueError("batches must be disjoint bitsets")
        self.t, self.weight = t, weight
        self.universe |= batch
        if self.universe and self.universe & (self.universe+1):
            raise ValueError("use consecutive version numbers from zero")
        self.book.universe_steps += int(bool(self.universe))
        if self.audit:
            row = tuple(self._weight(b) for b in bits(self.universe))
            assert not self.rows or all(now <= was for now, was in zip(row, self.rows[-1]))
            self.rows.append(row)
        self.rank += 1
        if self.audit:
            for b in bits(batch):
                self.birth[b] = self.rank
        new = self._weight(batch)
        self.book.initial += new
        self._drain(batch, new)
        stop = F(t)
        while self.now < stop:
            if self.audit:
                self._check()
            if self._jump(stop):
                continue
            nxt = min((b.end for p in self.pools for b in p.blocks
                       if b.end > self.now), default=stop)
            finish = min(nxt, stop)
            if self.guard:
                cut = self.guard[2]
                paid = max(F(0), min(finish, cut)-self.now)
                self.book.guard_paid += paid
                self.book.guard_dual += finish-self.now-paid
            self.now = finish
            if self.now < stop:
                self._drain()
        if self.audit:
            self._check(left_limit=True)
        out = tuple(sorted([b.mask for p in self.pools for b in p.blocks]
                           + ([self.zero] if self.zero else [])))
        assert total_mask(out) == self.universe
        self.book.reads += len(out)
        self.book.writes += sum(self._weight(m) for m in set(out).difference(cover))
        self.weight = None
        return out


def run_rows(rows: Iterable[Iterable], *, policy_type=DeadlinePools, **kwargs):
    """A row lists the current weight of every version so far, in birth order."""
    policy = policy_type(**kwargs)
    previous, paths, old = (), [], ()
    for t, data in enumerate(rows, 1):
        row = tuple(exact(x) for x in data)
        if len(row) < len(old) or any(v > u for u, v in zip(old, row)):
            raise ValueError("record weights must be non-increasing")
        def weight(mask):
            return sum((row[b.bit_length()-1] for b in bits(mask)), F(0))
        batch = (1 << len(row)) - (1 << len(old))
        previous = policy.step(t, batch, previous, weight)
        paths.append(previous)
        old = row
    return policy, tuple(paths)
