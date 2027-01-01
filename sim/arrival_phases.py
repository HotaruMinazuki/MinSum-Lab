"""One old arrival date, and coupled splits for full quotes at most 2.

Costs are rational. Rates enclose the exact real excesses from above.
Use a uniform U in [0,1) with Coupled.step(...), then call Coupled.files(U).
All prices are monotone-envelope quotes. Freeze a minimizing physical
superset at the creation of each virtual file when the original prices differ.
"""

from fractions import Fraction as Q


def det_feasible(cap, x):
    W, x = Q(cap), Q(x)
    if W < 0 or x < 0:
        return False
    if W <= 1 or x >= 1:
        return True
    # First k>=1 where the middle inequality fails, the other two are
    # nondecreasing in k. This avoids an unbounded search as x goes to 0.
    y = (x * x * (W + 1) + x * (W + 3) - W + 1) / (1 - x * x)
    k = max(1, y.numerator // y.denominator + 1)
    return 2 * k * x >= W - 1 or x * x * (W + k + 1) + k * x >= W - 1


def rnd_feasible(cap, x):
    W, x = Q(cap), Q(x)
    if W < 0 or x < 0:
        return False
    if W <= 1:
        return True
    lam = W / (W - 1)
    scale = W
    for j in range(1, 1 + int(W)):
        if j >= W:
            break
        # x*L >= 1+x across [j, min(j+1,W)].
        # Minimize the quadratic difference after clearing denominators.
        p = min(max(j, (W + j + 1 - x * scale / (1 + x)) / 2), W, j + 1)
        if x * scale * (W + p) < (1 + x) * (p - 1) * (W + j - p):
            return False
        scale *= lam
    return True


def rates(cap, digits=12):
    """Return certified rational upper endpoints for the two excesses.
    Evaluation of rnd_feasible takes ceil(cap)-1 interval tests at most.
    """
    W = Q(cap)
    if W < 0 or digits < 4:
        raise ValueError("cap or accuracy")
    if W <= 1:
        return Q(0), Q(0)

    def upper(f):
        n = 10**digits
        a, b = 0, n
        while a + 1 < b:
            y = (a + b) // 2
            if f(W, Q(y, n)):
                b = y
            else:
                a = y
        return Q(b, n)

    return upper(det_feasible), upper(rnd_feasible)


class Episode:
    """Start at one insertion, then call step with its quote and each quiet quote.
    With one surviving old cohort use its file and the batch file if split.
    """

    def __init__(self, birth, full, excesses):
        b, P = map(Q, (birth, full))
        if not 0 <= b <= P:
            raise ValueError("prices")
        self.b, self.P = b, P
        self.a, self.x = excesses
        self.k = -1
        self.all = P + 1 <= (1 + self.a) * (b + 2)
        self.F = Q(1) if P - b <= 1 else min(1 - self.x, self.x * (b + 2) / (P - b - 1))

    def step(self, quote):
        c = Q(quote)
        if not 0 <= c <= self.P or (self.k == -1 and c != self.P):
            raise ValueError("quote")
        self.k += 1
        self.P = c
        if self.k:
            self.all = self.all or c - 1 <= self.a * (self.b + 2 * self.k + 2)
            if self.F < 1 - self.x:
                self.F = (
                    1 - self.x
                    if c <= 1
                    else min(1 - self.x, (c * self.F + 2 * self.x) / (c - 1))
                )
        return self.all, self.F


def adjust(base, b, pair, triple, d1, d2):
    """Linear interpolation at up to two breakpoints in (2)."""

    def diff(q):
        return (1 + b) * (q - base) - d1 * max(0, pair - q) - (d2 - d1) * max(0, triple - q)

    if diff(base) == 0:
        return base
    lo = base
    for hi in sorted({triple, pair}):
        if hi <= lo:
            continue
        if diff(hi) >= 0:
            return lo - (hi - lo) * diff(lo) / (diff(hi) - diff(lo))
        lo = hi
    raise ArithmeticError("no root")


class Coupled:
    """One position on a circle selects all actions. Bit masks name files.
    Only the last three batches and two arc lengths are needed.
    """

    def __init__(self, cap, excess=None):
        self.W = Q(cap)
        if not 0 <= self.W <= 2:
            raise ValueError("requires 0 <= cap <= 2")
        self.x = rates(self.W)[1] if excess is None else Q(excess)
        if not 0 <= self.x <= Q(1, 4) or not rnd_feasible(self.W, self.x):
            raise ValueError("invalid bound")
        self.U = self.last = self.penult = 0
        self.start = Q(0)
        self.q = self.q1 = self.q2 = Q(1)
        self.quiet = False
        self.pair = self.triple = Q(0)
        self.q0 = Q(1)

    def step(self, new, price):
        """Advance by one frame. price is a table or a callable on file masks.
        Returns the exact full probability. Use files(u) for the actual decision.
        """
        if new & self.U:
            raise ValueError("repeated version id")
        self.U |= new
        if not self.U:
            return Q(1)

        def c(f):
            return Q(price(f) if callable(price) else price[f])

        P = c(self.U)
        if not 0 <= P <= self.W:
            raise ValueError("full price exceeds cap")
        if not new:
            self.quiet = True
            self.q = max(self.q, 1 - self.x)
            return self.q
        self.quiet = False
        self.start = (self.start + self.q) % 1
        self.q1, self.q2 = self.q, self.q1
        b = c(new)
        if not 0 <= b <= P:
            raise ValueError("not a monotone table")
        s = P - b - 1
        q0 = Q(1) if s <= 0 else min(1 - self.x, self.x * (b + 2) / s)
        pair = 1 - self.q1
        triple = pair - self.q2
        d1 = c(new | self.last) - b if pair > q0 else Q(0)
        d2 = c(new | self.last | self.penult) - b if triple > q0 else d1
        if not 0 <= d1 <= d2:
            raise ValueError("inconsistent suffix quotes")
        self.q0 = q0
        self.q = adjust(q0, b, pair, triple, d1, d2)
        self.pair = max(Q(0), pair - self.q)
        self.triple = max(Q(0), triple - self.q)
        self.last, self.penult, self.older = new, self.last, self.penult
        return self.q

    def files(self, u):
        """Evaluate a single uniform position u, shared by all frames."""
        if not self.U:
            return ()
        a = (Q(u) - self.start) % 1
        if a < self.q:
            return (self.U,)
        # Going backward from this arc's start, the preceding full arcs
        # abut. The same suffix is retained during any quiet frames.
        suffix = self.last
        if a < 1 - self.q1:
            suffix |= self.penult
            if a < 1 - self.q1 - self.q2:
                suffix |= self.older
        return self.U ^ suffix, suffix
