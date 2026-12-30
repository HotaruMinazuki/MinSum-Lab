"""Deterministic synthetic examples and theorem witnesses."""
from __future__ import annotations

from fractions import Fraction
from random import Random
from .model import KV, Decay


def figure5():
    """Mathieu et al., Figs. 5–7 / Lemma 2.9, D=2, N=18.

    Use the proof's endpoint 2^(N-1), which includes the last merge.
    The caption's shorter 2^16 endpoint would omit the final merge.
    """
    leaves = [1 << p for p, n in zip(range(9, 15), (64, 32, 16, 8, 8, 4), strict=True)
              for _ in range(n)]
    return tuple(leaves + [None] * ((1 << 17) - len(leaves)))


def pooled_bad(h=256, count=None):
    """Full-merge rent repeatedly pays a large old batch amid free writes."""
    return (h,) + (0,) * (count if count is not None else h)


def maturity_bad(n=12, w=None, cycles=None):
    """Each staggered heavy component is recycled with a fresh zero-weight batch."""
    w = n + 2 if w is None else w
    cycles = n if cycles is None else cycles
    if n < 1 or w <= n or cycles < 0:
        raise ValueError("need n >= 1, w > n and nonnegative cycles")
    return (w,) * n + ((None,) * (w - n - 1) + (0,) * n) * cycles


def static_cases(seed=41027, include_figure=False):
    rng = Random(seed)
    yield "empty", ()
    yield "leading_idle_zero", (None, None, 0, None, 0, None)
    yield "giant_then_micro", (10 ** 8,) + (Fraction(1, 100),) * 160
    yield "uniform", (1,) * 256
    yield "exponential_up", tuple(1 << i for i in range(100))
    yield "exponential_down", tuple(1 << i for i in reversed(range(100)))
    yield "nested", tuple((t & -t) ** 3 for t in range(1, 160))
    yield "long_idle", tuple([13, 21, 18, 19, 81] + [None] * 20_000)
    # 4,096 consecutive writes followed by one query, per the §1.2 reduction.
    yield "write_burst_one_read", (tuple(rng.randrange(16) for _ in range(4096)),)
    yield "read_write_reversal", (80,) * 24 + (None,) * 1024 + (2,) * 40
    yield "periodic", (1, 4, 16, None, None, 7, None) * 32
    yield "aperiodic", tuple(rng.choice([None, None, 0, 7, 2, 88, 27]) for _ in range(180))
    yield "binary_first_heavy", (2 ** 30,) + (0,) * 255
    yield "pooled_bad", pooled_bad()
    yield "maturity_bad", maturity_bad()
    if include_figure:
        yield "paper_D2", figure5()


def dynamic_cases(seed=41027, stress=False):
    rng = Random(seed)
    yield "same_key", tuple(KV("a", 10 + i, value=str(i)) for i in range(8))
    yield "expire_reinsert", (
        KV("k", 9, expires=3, tombstone=1, value="v1"), KV("z", 11),
        None, KV.delete("k"), KV("k", 3, value="v2"), None,
    )
    yield "deletes_and_reinserts", (
        tuple(KV(i, 6 + i) for i in range(6)),
        tuple(KV.delete(i) for i in (0, 1, 3)), None,
        tuple(KV(i, 22 - i) for i in (1, 4, 5)),
        KV.delete(4), KV(3, 20), None,
    )
    yield "hot_cold", tuple(KV("hot" if i % 3 else i, 1 + 2 ** i) for i in range(8))
    yield "sliding_hotspot", tuple(KV((i // 2) % 3, 2 + (i % 5)) for i in range(9))
    yield "expiry_gap_positive", (KV("x", 10, 3, 1), KV("y", 10), KV("z", 1), None)
    yield "expiry_gap_three", (KV("x", 10, 3), KV("y", 10), KV("z", 1))
    yield "decreasing", (Decay(8, ((3, 1),)), Decay(9, ((4, 2),)),
                         None, 1, None, 5, None, 4)
    yield "sparse_large_batches", tuple(tuple(
        KV(rng.randrange(4096), 1 << rng.randrange(12)) for _ in range(96))
        for _ in range(5))
    if stress:
        yield "sparse_stream", tuple(
            KV(rng.randrange(2 ** 19), 1 << rng.randrange(12)) for _ in range(4096))
        yield "moving_hot_and_cold", tuple(
            KV((i // 64) * 100 + rng.randrange(8) if rng.randrange(10) else 10000 + i,
               rng.randrange(1, 256)) for i in range(2048))
