"""Re-run two causal controls and an explicitly clairvoyant file-order trace."""

from argparse import ArgumentParser
import json
from pathlib import Path
from random import Random

from ..flow import offline
from .collect_bytes import panel
from .meter import F, H, low
from .run import run

MODES = ("stock", "meter", "oracle")


def lower_plan(n, k, trace):
    bill, decisions = offline([(x, F[0], H[0], low(n[x])) for x in trace], k)
    return bill, tuple(d[0] if d else -1 for d in decisions[:-1])


def collect(binaries, output, temp):
    rng = Random(808057)
    with output.open("x", encoding="utf8", newline="\n") as f:
        for job in panel():
            name, n, k, trace = job
            bound, decisions = lower_plan(n, k, trace)
            order = list(MODES)
            rng.shuffle(order)
            for m in order:
                plan = decisions if m == "oracle" else None
                r = run(binaries, job, m, temp, meter=True, plan=plan)
                print(json.dumps(r, separators=(",", ":")), file=f, flush=True)
            print(name, bound, flush=True)


if __name__ == "__main__":
    p = ArgumentParser()
    p.add_argument("binaries", type=Path)
    p.add_argument("output", type=Path)
    p.add_argument("--temp", type=Path)
    args = p.parse_args()
    collect(args.binaries, args.output, args.temp)
