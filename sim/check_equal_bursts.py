"""Check equal-weight Min-Sum lower certificates with integer and rational arithmetic.

No optimizer needed for verification. Optional --generate uses SciPy to find
supporting columns, then checks them from scratch. See EQUAL_BURSTS.md.
"""
import argparse
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from pathlib import Path

FILE = Path(__file__).with_name("equal_bursts.txt")
# denominator 100000 for target, 10000 for the two continuation guarantees.
CASES = [(4, 164925, 4970, 2077), (5, 165005, 5235, 2804), (6, 165030, 5195, 3034)]


def endpoints(kind, moves):
    """(writes, periods (name, read rate, arrival), continuation, size)."""
    if kind in ('0', '1'):
        n = 3
        cost = 7 + int(kind)
        waits = ([('x', 2, 2)] if kind == '1' else []) + [('y', 2, 3)]
    else:
        n = int(kind)
        cost, waits = 0, []
    for j, move in enumerate(moves, 1):
        w = n + j
        cost += 1
        if move in 'FDE':
            waits = waits + [(str(j), 3, w)]
        if move in 'FJ':
            yield cost + w - (move == 'J'), waits, True, w
            return
        cost += {'I': j-1, 'D': j, 'E': n}[move]
        yield cost, waits, False, w
        yield cost + w, waits + [(chr(96+j), 2, w)], True, w


def stack(kind):
    return [] if kind in '01' else [int(kind)]


def column(kind, end, word, r, d):
    """Replay a complete offline path. The left end of each stack is oldest."""
    w, waits, full, total = end
    s = stack(kind)
    assert len(word) + sum(s) == total
    rates = {}
    diff = Q(w)
    for i, keep in enumerate(map(int, word), sum(s)+1):
        assert 0 <= keep <= len(s)
        mass = 1 + sum(s[keep:])
        s[keep:] = [mass]
        diff -= r * mass
        rates[i] = len(s)
    assert sum(s) == total
    if full and len(s) == 1:
        diff += d.get(total, 0)
    return {'-': diff, **{key: h-r*rates[pos] for key, h, pos in waits}}


def solve(columns, keys):
    """Solve for mixture probabilities by exact elimination, or return None."""
    n = len(columns)
    assert n == len(keys)+1
    a = [[Q(1)] * (n+1)] + [[c.get(k, Q(0)) for c in columns] + [Q(0)] for k in keys]
    for j in range(n):
        idx = next((i for i in range(j, n) if a[i][j]), None)
        if idx is None:
            return None
        a[j], a[idx] = a[idx], a[j]
        a[j] = [v/a[j][j] for v in a[j]]
        for i in range(n):
            if i != j and a[i][j]:
                a[i] = [u-a[i][j]*v for u, v in zip(a[i], a[j])]
    return [row[-1] for row in a]


def margin(columns, keys, target):
    probs = solve(columns, keys)
    if not probs or min(probs) < 0:
        return None
    assert sum(probs) == 1
    coeffs = {k: sum(p*c.get(k, 0) for c, p in zip(columns, probs))
              for k in set().union(*columns)}
    if any(v < 0 for k, v in coeffs.items() if k != '-'):
        return None
    return coeffs['-'] - target


def check():
    proof = {}
    counts = Counter()
    gaps = {}
    for line in FILE.read_text(encoding="ascii").splitlines():
        cap, kind, moves, keys, *words = line.split()
        label = int(cap), kind, moves
        assert label not in proof
        proof[label] = ('' if keys == '-' else keys, words)
    for cap, num, a, b in CASES:
        r = Q(num, 100000)
        d = {5: Q(a, 10000), 6: Q(b, 10000)}

        def visit(kind, moves=''):
            label = cap, kind, moves
            if label not in proof:
                assert not moves or (moves[-1] in 'ID' and len(moves) < (cap if kind in '56' else 3))
                for letter in ('IEJ' if not moves else 'IDFEJ'):
                    visit(kind, moves+letter)
                return
            assert moves
            keys, words = proof.pop(label)
            ends = list(endpoints(kind, moves))
            choices = []
            for word in words:
                z, path = word.split('.')
                assert z.isdigit() and 0 <= int(z) < len(ends)
                choices.append(column(kind, ends[int(z)], path, r, d if kind in '01' else {}))
            gap = margin(choices, keys, d.get(int(kind), 0))
            assert gap is not None and gap > 0, (label, gap)
            counts[cap] += 1
            counts['witnesses'] += len(choices)
            gaps[cap] = min(gaps.get(cap, Q(1)), gap)

        for kind in '5601':
            visit(kind)
        assert Q(7, 4) > r
    assert not proof
    assert all(gap > Q(1, 100000) for gap in gaps.values())
    print('rows', dict(counts))
    print('minimum positive margins', {cap: str(value) for cap,value in gaps.items()})


@lru_cache(None)
def paths(old, arrivals):
    if arrivals == 0:
        return (('', int(old)),)
    return tuple((p + str(k), k+1) for p, size in paths(old, arrivals-1)
                 for k in range(min(size+1, 6)))


def generate():
    from scipy.optimize import linprog
    import numpy as np

    lines = []
    for cap, num, a, b in CASES:
        r = Q(num, 100000)
        d = {5: Q(a, 10000), 6: Q(b, 10000)}

        def visit(kind, moves='', candidates=None):
            options = {} if candidates is None else candidates.copy()
            if moves:
                ends = list(endpoints(kind, moves))
                prior = len(list(endpoints(kind, moves[:-1])))
                for i in range(prior, len(ends)):
                    end = ends[i]
                    s = stack(kind)
                    for path, _ in paths(bool(s), end[-1]-sum(s)):
                        c = column(kind, end, path, r, d if not s else {})
                        key = tuple(sorted((k,v) for k,v in c.items() if k!='-' and v))
                        name = str(i)+'.'+path
                        if key not in options or options[key][0]['-'] < c['-']:
                            options[key] = c,name
                cols, names = zip(*options.values())
                target = d.get(int(kind), 0)
                known = sorted(set().union(*cols)-{'-'})
                matrix = np.array([[-1]+[float(c.get(k,0)) for k in known] for c in cols])
                lp = linprog([1]+[0]*len(known), A_ub=matrix, b_ub=[-float(c['-']) for c in cols],
                             bounds=[(None, None)]+[(0, None)]*len(known), method='highs')
                if lp.success and lp.fun > float(target) + 1e-8:
                    ii = [i for i,v in enumerate(lp.ineqlin.marginals) if v < -1e-8]
                    support = [cols[i] for i in ii]
                    for keys in combinations(known, len(ii)-1):
                        gap = margin(support, keys, target)
                        if gap is not None and gap > 0:
                            lines.append(' '.join([str(cap),kind,moves,''.join(keys) or '-']+[names[i] for i in ii]))
                            return
                assert moves[-1] in 'ID' and len(moves) < (cap if kind in '56' else 3), (kind,moves,lp.fun)
            for letter in ('IEJ' if not moves else 'IDFEJ'):
                visit(kind, moves+letter, options)

        for kind in '5601':
            visit(kind)
    FILE.write_text('\n'.join(lines)+'\n', encoding='ascii', newline='\n')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("enable assertions")
    parser = argparse.ArgumentParser()
    parser.add_argument('--generate', action='store_true')
    if parser.parse_args().generate:
        generate()
    check()
