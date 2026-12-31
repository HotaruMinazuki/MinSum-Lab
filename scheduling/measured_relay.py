"""Rational relay from locally rounded measurements. See measured_relay.md."""
from fractions import Fraction as Q
from relay import Relay


class MeasuredRelay:
    """At frame t, sample each current price once. Record indices start at 0."""

    def __init__(self):
        self.policy = Relay()
        self.quotes = 0

    def next_quotes(self, n, sample):
        """sample(i, D) gives an integer within one of D times the true price."""
        old = self.policy.weights
        if not isinstance(n, int) or n < len(old):
            raise ValueError("append-only indices required")
        t = self.policy.t
        den = 8*n*(t+1)*(t+2)
        row = []
        for i in range(n):
            z = sample(i, den)
            self.quotes += 1
            if type(z) is not int or z < -1:
                raise ValueError("expected a rounded integer at least -1")
            price = Q(max(1, z+1), den)
            row.append(min(old[i], price) if i < len(old) else price)
        return self.policy.next_row(row)


class MeasuredRelayLSM:
    """The frame supplies version metadata. Only the sampler reads prices."""

    def __init__(self):
        self.virtual = MeasuredRelay()
        self.images = {}

    def next_frame(self, frame, sample):
        def current(i, den):
            return sample(i, den) if frame.latest & (1 << i) else 0
        selected = self.virtual.next_quotes(len(frame.history), current)
        self.images = {f: self.images[f] if f in self.images else frame.project(f)
                       for f in selected}
        return tuple(sorted(set(self.images.values())-{0}))
