"""Test the five-file algorithm with arbitrary mass and exact probabilities."""
import argparse
from collections import Counter
from fractions import Fraction as F
from itertools import product
import json
from pathlib import Path
from random import Random

from . import compact_cost, cover_dp, run
from .check_reset import integrator
from .check_four_slots import suffix_ledger
from .five_slots import FiveSlots, parameters
from .five_inequalities import recheck


def audit():
    values = recheck()
    lv, rng, stats = parameters(), Random(511732), Counter()
    visit = integrator(lv, stats)
    assert lv[5].bound == lv[5].cost < F("2.561379")
    def trial(ws, brute=False):
        xs = tuple(map(F, ws))
        visit(xs, 5)
        if brute:
            assert cover_dp(ws, 5).cost == compact_cost(ws, [1]*len(ws), 5)
            stats["overlap_dp"] += 1
        if any(xs):
            start = next(i for i, w in enumerate(xs) if w)
            suffix_ledger(xs[start:], lv, stats, k=5)
        assert run(xs, FiveSlots(rng)).max_components <= 5
        stats["inputs"] += 1

    for n in range(1, 7):
        for ws in product((0, 1, 13), repeat=n):
            trial(ws, n <= 3)
    for _ in range(160):
        trial([rng.choice((0, 1, 1, 3, F(1, 83), 100, 10000))
               for _ in range(rng.randrange(8, 15))])
    for mult in (10, 100, 10000):
        trial([mult**3, mult, 3, 2, 1, 1, 0, 1, 1, 0, 0, 0, 100])
        trial([mult**4, mult**2, mult, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0])
        trial([mult**3, mult**2, mult**2, mult**2, mult, mult, 1, 1, 1, 1, 0, 0, 0])
    for _ in range(32):
        x = [None, (0, 0), (3, 9), (1, 0, 8), 1, None, 0, 1, 0, 0, 0]
        assert run(x, FiveSlots(rng)).max_components <= 5
        stats["mixed_batches"] += 1
    assert stats["earlier_resets"] and stats["positive_tail_terms"] and stats["positive_savings"]
    return {"counts": dict(stats), "bound": str(lv[5].cost),
            "inequalities": values}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    parser = argparse.ArgumentParser()
    parser.add_argument("--save", action="store_true")
    data = audit()
    path = Path(__file__).with_name("logs")/"five_slots.json"
    if parser.parse_args().save:
        path.write_text(json.dumps(data, sort_keys=True, indent=2)+"\n",
                        encoding="utf8", newline="\n")
    else:
        assert data == json.loads(path.read_text(encoding="utf8"))
    print(data)
