"""Offline extra-slot constructions for additive weights. See research/SPARE_SLOT.md."""
from collections import Counter
from dataclasses import dataclass

from .exact import _tree
from .model import Number, amount, validate_k


@dataclass(frozen=True)
class Plans:
    original: tuple[int, ...]
    alternatives: tuple[tuple[int, ...], ...]
    top_only: tuple[int, ...]
    top_rewrites: Number
    ranked: dict[tuple[int, int], Number]


def interval(a, b):
    """Bit mask for [a,b)."""
    return (1 << b)-(1 << a)


def assign(free, children):
    """Assign one distinct free color per child, avoiding its own set."""
    if not children:
        return {}
    active = [i for i, (_, _, group) in enumerate(children) if group]
    chosen = {}
    if len(active) >= 2:
        for i, nxt in zip(active, active[1:]+active[:1]):
            chosen[i] = min(children[nxt][2])
    elif active:
        i, = active
        chosen[i] = min(free-children[i][2])
    for i in range(len(children)):
        if i not in chosen:
            chosen[i] = min(free-set(chosen.values()))
    assert len(set(chosen.values())) == len(children)
    assert all(c in free-children[i][2] for i, c in chosen.items())
    return {c: children[i][0] for i, c in chosen.items()}


def plans(values, d, quotas=None):
    """Return alternative paths as the one file built per nonempty frame.

    Each input index denotes an entire batch including any zero-weight one.
    quotas[h-1] is how many heaviest children to select when the new height is h.
    """
    validate_k(d)
    if d is None:
        raise ValueError("need a hard capacity")
    ws = tuple(map(amount, values))
    n = len(ws)
    if quotas is None:
        quotas = tuple(range(d, 1, -1))
    if len(quotas) != d-1 or any(type(m) is not int or not 0 <= m <= d-i
                                for i, m in enumerate(quotas)):
        raise ValueError("one quota in [0,d-h+1] for each height 1 through d-1")
    _, starts = _tree(ws, [1]*n, d, fast=False)
    prefix = [0]
    for w in ws:
        prefix.append(prefix[-1]+w)
    original = tuple(interval(a, i+1) for i, a in enumerate(starts))
    colors = set(range(1+sum(quotas)))
    paths = [list(original) for _ in colors]
    only = list(original)
    ranked = Counter()
    top = 0
    # Logical stack entries hold (file mask, weight, reserved color set).
    stack = []
    i = 0
    while i < n:
        mask = original[i]
        popped = []
        while stack and stack[-1][0] & mask:
            child = stack.pop()
            assert child[0] & mask == child[0]
            popped.append(child)
        h = len(stack)+1
        free = colors.difference(*(group for _, _, group in stack))
        assert 1 <= h <= d
        if h == d:
            assert not popped
            # Run of replacements in the last slot, ending before a lower pop.
            a = i
            while i < n and starts[i] == a:
                i += 1
            c = min(free)
            _, local = _tree(ws[a:i], [1]*(i-a), 2, fast=False)
            for t, s in enumerate(local, a):
                assert original[t] == interval(a, t+1)
                top += prefix[t]-prefix[a]
                paths[c][t] = only[t] = interval(a+s, t+1)
            stack.append((original[i-1], prefix[i]-prefix[a], {c}))
            continue
        popped.sort(key=lambda row: -row[1])
        for rank, (_, mass, _) in enumerate(popped, 1):
            ranked[h, rank] += mass
        chosen = assign(free, popped[:quotas[h-1]])
        for color, keep in chosen.items():
            paths[color][i] ^= keep
        stack.append((mask, prefix[i+1]-prefix[starts[i]], set(chosen)))
        i += 1
    return Plans(original, tuple(map(tuple, paths)), tuple(only), top, dict(ranked))


def near_tight(d, n):
    """Integer Fibonacci approximation to the limiting family, n >= 5."""
    if d < 1 or n < 5:
        raise ValueError("use d >= 1 and at least five tail batches")
    fib = [0, 1]
    for _ in range(n):
        fib.append(fib[-1]+fib[-2])
    x, y = fib[n-2], fib[n-3]
    unit = 2*(3*x+y)
    out = []
    for r in range(d, 1, -1):
        out.extend([unit]*r)
        out.append((d+1)**2*unit)
    prefix = [0]+[2*fib[j+1] for j in range(1, n-2)]+[2*x+y, 4*x, 4*x]
    assert len(prefix) == n+1
    out.extend(b-a for a, b in zip(prefix, prefix[1:]))
    return tuple(out)
