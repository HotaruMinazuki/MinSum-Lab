"""Independent stress of the lazy cancellation, logical slots and issuance histories.
Run as python -B -m decline.general.audit_lazy 2800 from the project root.
"""

from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from math import floor, ceil
from random import Random
import sys
from sim.model import union

thin = __name__ == "__main__" and "--thin" in sys.argv
salvage = thin or __name__ == "__main__" and "--salvage" in sys.argv
restore = salvage or __name__ == "__main__" and "--restore" in sys.argv
marked = restore or (__name__ == "__main__" and "--marks" in sys.argv)
carry = marked or (__name__ == "__main__" and "--carry" in sys.argv)
if thin:
    from .thin import (
        ThinIntervals as LazyIntervals,
        ThinMeasured as LazyMeasured,
        RATE, EPS, L, coefficients,
    )
elif salvage:
    from .salvage import (
        SalvageIntervals as LazyIntervals,
        SalvageMeasured as LazyMeasured,
        RATE, EPS, L, coefficients,
    )
elif restore:
    from .restore import (
        RestoreIntervals as LazyIntervals,
        RestoreMeasured as LazyMeasured,
        RATE, EPS, L, coefficients,
    )
elif marked:
    from .marks import (
        MarkIntervals as LazyIntervals,
        MarkMeasured as LazyMeasured,
        RATE, EPS, L, coefficients,
    )
elif carry:
    from .carry import (
        CarryIntervals as LazyIntervals,
        CarryMeasured as LazyMeasured,
        RATE, EPS, L, coefficients,
    )
else:
    from .lazy import LazyIntervals, LazyMeasured, RATE, EPS, L, coefficients

rng = Random(297725)
stats = Counter()


def slots(pools):
    return sum(len(p.files) + bool(p.packet) for p in pools)


def cost_files(pools):
    return {f.image for p in pools for f in p.files if f.image} | {
        p.image for p in pools if p.image
    }


class Track:
    def jump_cycle(self, pool):
        before = self.now
        super().jump_cycle(pool)
        if self.now > before:
            stats["jumps"] += 1
            if carry:
                assert not pool.debt

    def inspect(self):
        self.ordered()
        assert union(cost_files(self.pools)) == self.universe
        assert len(cost_files(self.pools)) <= slots(self.pools)
        for p in self.pools:
            assert bool(p.packet) or not p.image
            assert not p.packet & ~(p.image | union(f.image for f in p.files))
            assert all(not x.block & ~f.image for f in p.files for x in f.parts)
            assert all(f.end <= p.cap for f in p.files)
            if p.mode == "sleep":
                assert any(q.cap > p.cap and q.wake == p.wake for q in self.pools)
        ptr = 0
        for p in sorted(self.pools, key=lambda p: -p.cap):
            for b in sorted(self.local(p), key=lambda v: v & -v) + (
                [p.packet] if p.packet else []
            ):
                assert b == (1 << b.bit_length()) - (1 << ptr)
                ptr = b.bit_length()
        assert (1 << ptr) - 1 == self.universe
        return {
            j: p.cap
            for p in self.pools
            for j in range(ptr)
            if (1 << j) & (p.packet | union(self.local(p)))
        }

    def settle(self, p):
        old = self.inspect()
        before = slots(self.pools)
        prior = len(cost_files(self.pools))
        occ = sum(len(pool.files) + 1 for pool in self.pools)
        super().settle(p)
        new = self.inspect()
        assert all(old[i] <= new[i] for i in old)
        assert slots(self.pools) <= before
        stats["phys_increase"] += len(cost_files(self.pools)) > prior
        stats["reserved_increase"] += sum(len(pool.files) + 1 for pool in self.pools) > occ
        stats["events"] += 1

    def cancel(self, *args):
        old = self.inspect()
        super().cancel(*args)
        new = self.inspect()
        assert all(old[i] <= new[i] for i in old)
        stats["screens"] += 1

    def interests(self, birth):
        queue = []
        receipts = self.with_transfers().receipts if marked else self.receipts
        for block, first, second, lo, hi in sorted(receipts, key=lambda p: (p[3], p[4])):
            born = birth[(block & -block).bit_length() - 1]
            assert born <= first <= second and first <= lo < hi <= second + 1
            queue = [x for x in queue if x[2] > lo]
            for b, f, h in queue:
                assert f < born or first < b
                stats["concurrent_receipt_pairs"] += 1
            queue.append((born, first, hi))
        stats["receipts"] += len(receipts)


class Exact(Track, LazyIntervals):
    pass


class Measured(Track, LazyMeasured):
    pass


def run(tid):
    noisy = tid % 3 == 1
    cls = Measured if noisy else Exact
    # Use the prescribed parameters for the main proofs, plus looser
    # screening tolerances to create more near-tied query groups.
    eps = (EPS, EPS, Q(1, 8), Q(1, 2))[tid % 4]
    a = cls(jumps=False, audit=True, eps=eps)
    b = cls(jumps=True, audit=True, eps=eps)
    model = tid % 5
    birth, wt, key = [], [], []
    key_count = rng.randint(1, 6)
    memory = set()
    write = 0
    # Reference updates with and without full-merge charge.
    cap = 10000000
    for t in range(rng.randrange(8, 24)):
        add = rng.random() < 0.85
        if add:
            if rng.random() < 0.4:
                i = rng.randrange(len(wt) + 1)
                scale = rng.choice([0, Q(1, 4), Q(1, 5), Q(1, 8)])
                for j in range(i, len(wt)):
                    wt[j] = max(wt[j] * scale, Q(1, 2))
            birth.append(t)
            wt.append(rng.choice([Q(1, 2), 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 16, 20, 32, 64]))
            key.append(rng.randrange(key_count))
            if rng.random() < 0.08:
                cap = min(cap, rng.randint(1, 30))
        n = len(wt)

        @lru_cache(None)
        def val(mask):
            if not mask:
                return Q(0)
            w = {}
            for j in range(n):
                if mask >> j & 1:
                    k = key[j] if model in (1, 3, 4) else j
                    w[k] = wt[j]
            cost = max(w.values()) if model in (2, 3) else sum(w.values())
            return RATE * min(cost, cap if model == 4 else 10000000)

        @lru_cache(None)
        def quote(i, j):
            assert 0 <= i < j <= n
            q = val((1 << j) - (1 << i))
            if noisy:
                y = q * 131072
                return floor(y + 1) if (i * 3 + j + tid) % 2 == 0 else ceil(y - 1)
            return q

        before = a.inspect()
        ca = a.advance(add, quote)
        cb = b.advance(add, quote)
        assert ca == cb
        assert repr(a.pools) == repr(b.pools)
        after = a.inspect()
        assert all(before[i] <= after[i] for i in before)
        for field in (
            "H0",
            "H1",
            "area",
            "built",
            "paid",
            "loss",
            *(("late", "boundary_loss") if carry else ("advanced",)),
            "boundary",
            "retired",
            "dead",
            "remote",
            "P",
            "packet_write",
            *(("matched",) if marked else ()),
            *(("earned", "returned") if salvage else ()),
        ):
            assert getattr(a, field) == getattr(b, field)
        if add:
            for i in range(n - 1):
                block = (1 << (n - 1)) - (1 << i)
                price = val(block) + Q(1, 65536)
                assert sum(v for x, v in a.snapshots[-1].items() if not x & ~block) <= max(
                    a.kappa * (1 + eps) * price, a.budgets[-1]
                )
        write += sum(val(c) for c in set(ca) - memory)
        memory = set(ca)
        assert write <= a.paid
        assert a.paid + a.reads <= (1 + a.factor) * (a.B0 + a.P) + L * a.H1
        stats["frames"] += 1
    a.interests(birth)
    stats.update({"cnt_" + key: x for key, x in a.stats.items()})
    stats["histories"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    print([float(x) for x in coefficients(EPS)], flush=True)
    for tid in range(int(sys.argv[1])):
        try:
            run(tid)
        except Exception:
            print("failed", tid, dict(stats), flush=True)
            raise
    if int(sys.argv[1]) == 2800:
        assert stats["frames"] == 43266
    print(dict(stats))
