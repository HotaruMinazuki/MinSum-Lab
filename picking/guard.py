"""Exact deterministic prefix guarantees for the stable-range model. See GUARD.md."""

from fractions import Fraction as Q

from .stable import Stable


def unconstrained(t):
    """Return 1/r_C and a maximizing normalized rate vector on one conflict."""
    w = [1 + Q(x) for x in t]
    if not w or min(w) < 1:
        raise ValueError("nonempty conflict, nonnegative prices required")
    d = len(w)
    j = w.index(max(w))
    if (d - 1) * w[j] >= sum(w):
        rates = [Q(0)] * d
        rates[j] = 1 / w[j]
        return 1 - rates[j], tuple(rates)
    return 1 - (d - 1) / sum(w), (1 / sum(w),) * d


def single(t, j, beta):
    """Fast closed form when one baseline lacks j after the request."""
    if beta < 1:
        raise ValueError("beta must be >= 1")
    u, rates = unconstrained(t)
    if u == 1:
        return u, rates
    alpha = max(Q(0), (1 / Q(beta) - u) / (1 - u))
    v = 1 / (1 + Q(t[j]))
    y = [(1 - alpha) * x for x in rates]
    y[j] += alpha * v
    return (1 - alpha) * u + alpha * (1 - v), tuple(y)


def joint(t, g):
    """Return (inverse factor, rates), or None for incompatible guards.

    g[i] is the largest required inverse baseline factor assigned to coordinate i.
    Zero inverse OPT factor means no finite OPT factor. Rates are still usable.
    """
    if len(g) != len(t) or any(x < 0 or x > 1 for x in g):
        raise ValueError("one inverse factor in [0,1] per label")
    u, rates = unconstrained(t)
    if u == 1:
        return u, rates
    h = 1 - u
    w = [1 + Q(x) for x in t]
    gamma = [1 - Q(x) for x in g]
    p, q = h, Q(1)
    for i in sorted(range(len(g)), key=gamma.__getitem__):
        if q * gamma[i] >= p:
            break
        c = 1 - h * w[i]
        p -= c * gamma[i]
        q -= c
        if q <= 0:
            return None
    s = p / q
    excess = [max(Q(0), s - b) for b in gamma]
    if s > 1 or sum(excess) > s:
        return None
    mass = 1 - sum(e * x for e, x in zip(excess, w))
    y = tuple(e + mass * a for e, a in zip(excess, rates))
    return 1 - s, y


class Guarded(Stable):
    """Use the actual *post-request* sets of legal online baselines."""

    def __init__(self, costs, legal, betas):
        super().__init__(costs, legal)
        betas = tuple(betas)
        if any(beta < 1 for beta in betas):
            raise ValueError("factors below one")
        self.guards = [1 / Q(beta) for beta in betas]
        self.snapshots = []

    def request(self, i, snapshots):
        states = [frozenset(S) for S in snapshots]
        if len(states) != len(self.guards) or not all(self.legal(S) for S in states):
            raise ValueError("need one legal post-state per baseline")
        self.snapshots = states
        return super().request(i)

    def _choice(self, C):
        for i in C:
            if not self.b[i]:
                return i
        t = [Q(self.a[i], self.b[i]) for i in C]
        g = [Q(0)] * len(C)
        for required, S in zip(self.guards, self.snapshots):
            j = next(q for q, i in enumerate(C) if i not in S)
            g[j] = max(g[j], required)
        solution = joint(t, g)
        if solution is None:
            raise ValueError("incompatible local factors")
        _, rates = solution
        step, victim = min(((self.b[i] - self.z[i]) / r, i) for i, r in zip(C, rates) if r)
        for i, r in zip(C, rates):
            self.z[i] += step * r
        return victim


class Priority(Guarded):
    """One designated baseline evicts the first active label in a fixed order.

    Special case: equal slots. No baseline replay is needed.
    """

    def __init__(self, costs, k, beta, evict_first):
        super().__init__(costs, lambda S: len(S) <= k, [beta])
        self.order = {v: i for i, v in enumerate(evict_first)}
        if self.order.keys() != self.a.keys():
            raise ValueError("expected a permutation of the labels")
        self.beta = Q(beta)

    def request(self, i):
        return Stable.request(self, i)

    def _choice(self, C):
        for i in C:
            if not self.b[i]:
                return i
        principal = min(C, key=self.order.__getitem__)
        t = [Q(self.a[i], self.b[i]) for i in C]
        _, rates = single(t, C.index(principal), self.beta)
        step, victim = min(((self.b[i] - self.z[i]) / r, i) for i, r in zip(C, rates) if r)
        for i, r in zip(C, rates):
            self.z[i] += step * r
        return victim


class Reserve:
    """Cap prefix costs vs one baseline while permitting arbitrary proposals.

    Choose a permutation of the present labels as the proposed eviction order.
    This version has only a baseline guarantee. See GUARD.md.
    """

    def __init__(self, costs, legal, beta, initial=0):
        self.model = Stable(costs, legal)
        if beta < 1 or initial < 0:
            raise ValueError("need beta >= 1 and initial >= 0")
        self.beta = Q(beta)
        self.charge = self.ref_charge = initial
        self.present, self.reference = set(), set()
        self.vetoes = 0

    def request(self, i, reference, order):
        a, b = self.model.a, self.model.b
        self.charge += a[i] + (0 if i in self.present else b[i])
        self.ref_charge += a[i] + (0 if i in self.reference else b[i])
        self.reference = set(reference)
        self.present.add(i)
        order = tuple(order)
        if (
            not self.model.legal(frozenset(self.reference))
            or set(order) != self.present
            or len(order) != len(self.present)
        ):
            raise ValueError("bad reference or eviction order")
        spent = self.charge + sum(b[j] for j in self.reference - self.present)
        allowance = self.beta * self.ref_charge
        if spent > allowance:
            raise ValueError("inconsistent reference trajectory")
        victims = []
        for j in order:
            if self.model.legal(frozenset(self.present)):
                break
            if j in self.reference:
                if spent + b[j] > allowance:
                    self.vetoes += 1
                    continue
                spent += b[j]
            self.present.remove(j)
            victims.append(j)
        assert self.model.legal(frozenset(self.present))
        return victims
