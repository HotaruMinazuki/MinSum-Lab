"""Cold-block checks against an offline current-version cover.

State is the set of immutable logical files on display. The comparator
needs to cover only current versions (including markers). It may keep
stale rows, omit them, duplicate useful rows in multiple files, or
reorganize in a read-only step. It pays no merge input charge.
"""
from itertools import chain, combinations
from math import ceil

from .model import frames, union
from .exact import SearchLimit


def headed(price):
    return max(1, ceil(price))


def resident_dp(xs, block=headed):
    """Literal family DP. Return (cost, file sets) for at most three IDs.

    Empty files and repeated identical files are unnecessary. Removing
    them never creates a new file or uncovers an ID. All other subsets
    of the family of available nonempty files are enumerated.
    """
    last = {frozenset(): (0, ())}
    for f in frames(xs):
        if f.universe > 7:
            raise SearchLimit("literal current-version DP supports up to three versions")
        files = range(1, f.universe+1)
        price = {s: block(f.global_weight(s)) for s in files}
        now = {}
        for option in chain.from_iterable(combinations(files, r) for r in range(len(files)+1)):
            if f.latest & ~union(option):
                continue
            c = frozenset(option)
            val, path = min((v+sum(price[g] for g in c-old), hist)
                            for old, (v, hist) in last.items())
            now[c] = val+len(c), path+(option,)
        last = now
    return min(last.values())
