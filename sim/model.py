"""Causal simulator for Mathieu et al. Definitions 1.1 and 1.2.

Python integers encode sets of *record versions*, not keys.  An empty insertion
is the mask zero.  A non-empty insertion of zero weight has a nonzero mask.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Callable, Iterable, Iterator, Protocol

Number = int | Fraction
Cover = tuple[int, ...]


def amount(x: Number | str) -> Number:
    """Reject inexact floating point inputs. Strings denote exact rationals."""
    if isinstance(x, str):
        x = Fraction(x)
    if type(x) not in (int, Fraction) or x < 0:
        raise ValueError(f"expected nonnegative integer or rational, got {x!r}")
    return x


@dataclass(frozen=True, slots=True)
class Decay:
    """Non-increasing weight, drops specified by absolute, 1-based times."""
    size: Number
    drops: tuple[tuple[int, Number], ...] = ()

    def __post_init__(self):
        w = amount(self.size)
        object.__setattr__(self, "size", w)
        last = 0
        parsed = []
        for t, val in self.drops:
            val = amount(val)
            if type(t) is not int or t <= last or val > w:
                raise ValueError("drops require increasing positive times and nonincreasing sizes")
            last, w = t, val
            parsed.append((t, w))
        object.__setattr__(self, "drops", tuple(parsed))


@dataclass(frozen=True, slots=True)
class KV:
    """One physical key version. Batch order breaks ties in timestamps."""
    key: str | int
    size: Number
    expires: int | None = None
    tombstone: Number = 0
    deleted: bool = False
    value: str | bytes | None = None

    def __post_init__(self):
        if type(self.key) not in (str, int):
            raise TypeError("keys must be strings or integers")
        w, z = amount(self.size), amount(self.tombstone)
        object.__setattr__(self, "size", w)
        object.__setattr__(self, "tombstone", z)
        if z > w:
            raise ValueError("expiry marker is larger than the record")
        if self.expires is not None and (type(self.expires) is not int or self.expires < 1):
            raise ValueError("expiration must be a positive integer")
        if self.deleted and (self.expires is not None or self.value is not None):
            raise ValueError("explicit tombstones carry no value or expiration")

    @classmethod
    def delete(cls, key: str | int, size: Number = 1) -> KV:
        return cls(key, size, deleted=True)

    def visible(self, t: int) -> bool:
        return not self.deleted and (self.expires is None or self.expires > t)


Item = Number | str | KV | Decay
Batch = Item | None | tuple[Item, ...] | list[Item]


def unpack(batch: Batch) -> tuple[Number | KV | Decay, ...]:
    if batch is None:
        return ()
    if not isinstance(batch, (tuple, list)):
        batch = (batch,)
    return tuple(x if isinstance(x, (KV, Decay)) else amount(x) for x in batch)


def members(s: int) -> Iterator[int]:
    """Yield singleton masks without touching absent versions."""
    if type(s) is not int or s < 0:
        raise ValueError("invalid mask")
    while s:
        b = s & -s
        yield b
        s -= b


def union(sets: Iterable[int]) -> int:
    out = 0
    for s in sets:
        out |= s
    return out


def validate(cover: Iterable[int], universe: int, k: int | None = None) -> Cover:
    cover = tuple(cover)
    if any(type(s) is not int or s <= 0 for s in cover):
        raise ValueError("components must be nonempty, positive integer bitmasks")
    if len(set(cover)) != len(cover):
        raise ValueError("duplicate component in a set cover")
    if k is not None and len(cover) > k:
        raise ValueError(f"cover exceeds k={k}")
    if union(cover) != universe:
        raise ValueError(f"illegal cover {cover} for universe {universe}")
    return cover


def validate_k(k: int | None) -> None:
    if k is not None and (type(k) is not int or k < 1):
        raise ValueError("k must be a positive integer")


@dataclass(frozen=True, slots=True)
class Frame:
    """Only current costs. No remaining horizon or future drop schedule."""
    t: int
    batch: int
    universe: int
    sizes: tuple[Number, ...]
    latest: int
    # For each index, mask of versions of the same key up to that index.
    history: tuple[int, ...]
    # Prefix sums speed interval components; used only for additive frames.
    prefix: tuple[Number, ...]

    def _check(self, s: int) -> None:
        if type(s) is not int or not 0 <= s <= self.universe:
            raise ValueError("mask references an unavailable record")

    def _sum(self, s: int) -> Number:
        if not s:
            return 0
        lo = (s & -s).bit_length() - 1
        hi = s.bit_length()
        if (s >> lo) + 1 == 1 << (hi - lo):
            return self.prefix[hi] - self.prefix[lo]
        return sum(self.sizes[b.bit_length() - 1] for b in members(s))

    def weight(self, s: int) -> Number:
        """Definition 1.2 LSM: only newest *inside s*, with marker on expiry."""
        self._check(s)
        if self.latest == self.universe:
            return self._sum(s)
        total = 0
        while s:
            i = s.bit_length() - 1
            total += self.sizes[i]
            s &= ~self.history[i]
        return total

    def global_weight(self, s: int) -> Number:
        """Definition 1.2 decreasing instance obtained from LSM (§3.3)."""
        self._check(s)
        return self._sum(s & self.latest)

    def project(self, s: int) -> int:
        """Freeze this projection at the *birth* of s, not at each query."""
        self._check(s)
        if self.latest == self.universe:
            return s
        return union(self.history[b.bit_length() - 1] for b in members(s & self.latest))


def frames(xs: Iterable[Batch]) -> Iterator[Frame]:
    """Read exactly one next batch each time the consumer requests a frame."""
    history: list[int] = []
    sizes: list[Number] = []
    scheduled: dict[int, list[tuple[int, Number]]] = {}
    last: dict[str | int, int] = {}
    universe = latest = 0
    packed = ((), (), (0,))
    for t, raw in enumerate(xs, start=1):
        due = scheduled.pop(t, ())
        for i, w in due:
            sizes[i] = w
        prev = universe
        for obj in unpack(raw):
            i = len(sizes)
            bit = 1 << i
            hist = bit
            if isinstance(obj, KV):
                if obj.key in last:
                    j = last[obj.key]
                    latest ^= 1 << j
                    hist |= history[j]
                last[obj.key] = i
                events = () if obj.expires is None else ((obj.expires, obj.tombstone),)
                w = obj.size
            elif isinstance(obj, Decay):
                w, events = obj.size, obj.drops
            else:
                w, events = obj, ()
            for when, val in events:
                if when <= t:
                    w = val
                else:
                    scheduled.setdefault(when, []).append((i, val))
            history.append(hist)
            sizes.append(w)
            universe |= bit
            latest |= bit
        if due or universe != prev:
            prefix = [0]
            for w in sizes:
                prefix.append(prefix[-1] + w)
            packed = (tuple(sizes), tuple(history), tuple(prefix))
        yield Frame(t, universe ^ prev, universe, packed[0], latest, packed[1], packed[2])


class Policy(Protocol):
    def step(self, t: int, batch: int, cover: Cover,
             weight: Callable[[int], Number]) -> Iterable[int]: ...


@dataclass(frozen=True, slots=True)
class Trace:
    build: Number
    read: int
    covers: tuple[Cover, ...]
    k: int | None = None
    max_components: int = 0
    peak_build: Number = 0
    builds: int = 0
    steps: int = 0

    @property
    def cost(self) -> Number:
        return self.build if self.k is not None else self.build + self.read


class Replay:
    """Score a prescribed witness, with no claim that the witness is online."""
    def __init__(self, covers: Iterable[Cover]):
        self.covers = iter(covers)

    def step(self, t, batch, cover, weight):
        try:
            return next(self.covers)
        except StopIteration as exc:
            raise ValueError(f"witness stopped before step {t}") from exc


def run(xs: Iterable[Batch], policy: Policy, k: int | None = None, *,
        lift: bool | None = None, keep: bool = True) -> Trace:
    """Simulate an online policy, or check an explicitly supplied Replay.

    With lift=True, run the policy against *global* decreasing weights and
    transform each newly born logical component into a frozen LSM component.
    Only the final physical cover is billed. Old occurrences may coincide
    after projection, so the physical cover must be deduplicated.
    """
    policy_k = getattr(policy, "k", None)
    if policy_k is not None:
        if k is not None and k != policy_k:
            raise ValueError("policy capacity differs from score capacity")
        k = policy_k
    validate_k(k)
    if lift is None:
        lift = getattr(policy, "lift", False)
    virtual: Cover = ()
    physical: Cover = ()
    frozen: dict[int, int] = {}
    path: list[Cover] = []
    build = read = peak = max_size = count = steps = 0
    for f in frames(xs):
        weight = f.global_weight if lift else f.weight
        virtual = validate(policy.step(f.t, f.batch, virtual, weight), f.universe, k)
        if lift and getattr(policy, "keep_suffix", False):
            # In §3.3, suffix births already have the correct physical cost.
            actual = virtual
            for s in set(actual).difference(physical):
                if f.weight(s) != f.global_weight(s):
                    raise ValueError("this birth cannot use the §3.3 identity map")
        elif lift:
            frozen = {s: frozen[s] if s in frozen else f.project(s) for s in virtual}
            actual = validate(dict.fromkeys(s for s in frozen.values() if s), f.universe, k)
        else:
            actual = virtual
        added = set(actual).difference(physical)
        charge = sum(f.weight(s) for s in added)
        build += charge
        read += len(actual)
        count += len(added)
        max_size = max(max_size, len(actual))
        peak = max(peak, charge)
        if keep:
            path.append(actual)
        physical = actual
        steps = f.t
    if isinstance(policy, Replay):
        for _ in policy.covers:
            raise ValueError("witness extends past input")
    return Trace(build, read, tuple(path), k, max_size, peak, count, steps)


def score(xs: Iterable[Batch], covers: Iterable[Cover], k: int | None = None,
          *, lift: bool = False, keep: bool = True) -> Trace:
    return run(xs, Replay(covers), k, lift=lift, keep=keep)


def ratio(alg: Number, opt: Number) -> Fraction:
    """Exact empirical ratio. Two zero costs satisfy the bound with C=1."""
    if opt == 0:
        if alg:
            raise ZeroDivisionError("unbounded ratio against zero optimum")
        return Fraction(1)
    return Fraction(alg, opt)
