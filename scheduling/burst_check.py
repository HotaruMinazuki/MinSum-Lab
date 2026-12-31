"""Exact, optimizer-free checks for burst_lower.md. Run with python -B -m scheduling.burst_check."""
from fractions import Fraction as F
from itertools import product

from .burst_rows import FOUR, THREE


def rows(data):
    for line in data.strip().splitlines():
        target, *weights = (F(int(s), 10**6) for s in line.split())
        yield target, [F(0), *weights]


def run(r, data, h, g, join, initial=F(0)):
    x = r - 1
    a = 2*x/r
    d = initial
    margins, starts = [], []
    cases = joins = 0
    bound, least = g, min(F(1), h-1, g-h)
    batches = 3
    assert 1 < h < g and F(3, 2) < r < 2
    # The terminal segment of each witness pays one mandatory write per
    # arrival. The full witness used for recursion also rewrites the old data.
    for goal, m in rows(data):
        n = len(m)-1
        assert n in (3, 4) and all(b > a for a, b in zip(m, m[1:]))
        assert d < goal < 1
        bound *= 1 + m[n]
        least = min(least, *(b-a for a, b in zip(m, m[1:])))
        batches += n
        times = {}
        for i in range(2, n):
            penalty = r*(i+1-int(join))-3
            pay = r*m[1] if join else 0
            s = (m[i]-m[i-1]-pay)/penalty
            assert penalty > 0 and s > 0
            times[i] = s

        for i in range(1, n+1):
            z, y, c = m[i], m[i-1], sum(m[1:i-1])
            terms = [z+c+1+y-r*z]
            if i >= 2:
                # For the old-data branch an extra unit is independent of
                # all writes of new records, including earlier joint writes.
                for speed, extra in ((3, 0), (2, 1),
                                     (2, y if i == n else z+times[i])):
                    p = 2-F(speed)/r
                    assert 0 <= p <= 1
                    assert speed == r*((1-p)*2+p)
                    online = z+c+(1+z)+extra
                    split = z+y
                    full = z+y+1
                    terms.append(online-r*((1-p)*split+p*full)+p*d*(1+z))

            margins.extend(v-goal for v in terms)
            assert min(terms) >= goal, (d, goal, i, terms)
            # Enumerate all earlier immediate and delayed joint writes, and
            # both endpoints of each delayed interval. Independently price
            # the witness that coalesces the first two new records at most once.
            for pattern in product((None, F(0), F(1)), repeat=max(0, i-2)):
                delays = {j: b*times[j] for j, b in enumerate(pattern, 2) if b is not None}
                old_bonus = sum((m[j]-m[j-1]+3*t for j, t in delays.items()), F(0))
                grouped = int(join and bool(delays))
                old_bill = grouped*m[1]+sum((j+1-grouped)*t for j, t in delays.items())
                assert old_bonus >= r*old_bill
                cases += 1
                joins += grouped
        d = goal

    # From the empty instance, force a delayed full component at insertion 2 or 3.
    starts.append(1+h+g-r*g)
    for mass, split, full, cost in ((h, h, h+1, 2*h),
                                     (g, g+1, g+h, 2*g+1)):
        assert (1-a)*2*r+a*r == 2
        starts.append(cost-r*((1-a)*split+a*full)+a*d*mass)
    assert min(starts) > F(1, 100), starts
    power = 0
    while 2**power * least < bound:
        power += 1
    if initial:
        print(f"Conditional on a continuation value of {initial}. Counts exclude that continuation.")
    print(f"r={r} ({float(r):.5f}), rounds={len(data.strip().splitlines())}, "
          f"insertions<={batches}, spread<=2^{power}")
    print(f"row comparisons={len(margins)}, min slack={min(margins)}, "
          f"prefix checks={cases}, grouped={joins}")
    print(f"d={d}, initial margins={', '.join(map(str, starts))}")


if __name__ == "__main__":
    run(F("1.75326"), THREE, F("2.38"), F("4.44"), False)
    run(F("1.7754"), FOUR, F("2.34"), F("4.285"), True)
