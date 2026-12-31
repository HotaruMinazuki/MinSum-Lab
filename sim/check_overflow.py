"""All-column audit plus exact hard-cap comparisons, without floating point."""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
from random import Random

from .exact import cover_dp, opt_cost
from .model import Decay, KV, frames, score
from .overflow import Overflow


LOG = Path(__file__).with_name("logs") / "overflow.json"


def run():
    stats = Counter()
    rng = Random(542077)
    peaks = {}
    digest = sha256()

    def check(xs, k, kind, exact=True):
        machine = Overflow(k)
        path = []
        for f in frames(xs):
            path.append(machine.step(f))
            stats["frames"] += 1
            if exact:
                for h in range(1, k+1):
                    past = xs[:f.t]
                    if kind == "fixed":
                        bill = opt_cost(past, h)
                        if len(f.sizes) <= 3:
                            assert cover_dp(past, h).cost == bill
                            stats["cross_checks"] += 1
                    else:
                        bill = cover_dp(past, h).cost
                    machine.compare(h, bill)
                    stats["optima"] += 1
                    if bill:
                        group = f"{kind},{k},{h}"
                        ratio = machine.published/bill
                        if group not in peaks or ratio > Q(peaks[group]["ratio"]):
                            peaks[group] = {"ratio": str(ratio), "prefix": repr(past)}
            digest.update(f"{kind},{k},{f.t},{sorted(path[-1])},{machine.t},"
                          f"{machine.published},{machine.income},{machine.loss}\n".encode())
        assert score(xs, path, k).cost == machine.published
        stats.update(machine.stats)
        stats["loss_traces"] += machine.loss > 0
        stats["archive_traces"] += machine.zero_paid > 0
        stats[kind] += 1

    for k in range(1, 5):
        for xs in product((None, 0, 1, 3), repeat=4):
            check(xs, k, "fixed")
        for _ in range(24):
            drops = (Decay(4, ((2, 2), (4, 0))), Decay(3, ((3, Q(1, 2)),)),
                     Decay(0), Decay(2, ((4, 0),)))
            lsm = (KV("a", 4, 3, 1), KV("b", 2), KV.delete("a", 1),
                   KV("b", 0), KV("c", 1, 2, 0))
            for kind, values in (("falling", drops), ("lsm", lsm)):
                v = rng.choices(values, k=4)
                xs = (v[0], None, v[1], (v[2], v[3]), None)
                check(xs, k, kind)
        for xs in ((7, 3, 0, 2, 1, 3, 0, Q(1, 2), 0, None),
                   (0, 0, 2, 1, 8, 4, None, 2, 0, 3), (1,)*16):
            check(xs, k, "fixed")
        for _ in range(18):
            xs = tuple(rng.choice([None, KV("x", 3), KV.delete("x"), KV("y", 1),
                                   KV(rng.randrange(24), rng.randrange(7), rng.randrange(1, 21))])
                       for _ in range(20))
            check(xs, k, "long_lsm", exact=False)
    for field in ("ticks", "early", "loss_traces", "archive_traces", "frozen", "prepack"):
        assert stats[field], field
    return {"counts": dict(stats), "max_observed": peaks, "digest": digest.hexdigest()}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--save", action="store_true")
    args = parser.parse_args()
    data = run()
    if args.save:
        LOG.write_text(json.dumps(data, sort_keys=True, indent=2) + "\n",
                       encoding="utf8", newline="\n")
    else:
        assert data == json.loads(LOG.read_text("utf8"))
    print(data["counts"], data["digest"])


if __name__ == "__main__":
    main()
