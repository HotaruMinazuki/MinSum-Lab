"""Fresh byte-meter panel. One temporary DB per policy and trace."""

from argparse import ArgumentParser
import json
from pathlib import Path
from random import Random

from .run import run, total

MODES = ("stock", "control", "adapt", "meter", "tight", "steady")
TRAFFIC = ("uniform", "rotation", "skew", "reversal", "scatter", "periodic")


def panel():
    for seed, k, labels in [(901597, 2, 8), (700297, 3, 10), (454709, 4, 12), (816019, 5, 14)]:
        pool = list(range(40, 256, 16))
        Random(seed).shuffle(pool)
        sizes = tuple(pool[:labels])
        cheap = sorted(range(labels), key=sizes.__getitem__)
        for group, kind in enumerate(TRAFFIC):
            rng = Random(seed + group * 811)
            trace = []
            for i in range(288):
                if kind == "uniform":
                    x = rng.randrange(labels)
                elif kind == "rotation":
                    x = (rng.randrange(k) + (i // 48) * k) % labels
                elif kind == "skew":
                    x = rng.choices(
                        range(labels), weights=[1 / (j + 1) ** 1.2 for j in range(labels)]
                    )[0]
                elif kind == "reversal":
                    # The "cheap" zones go cold. Later the workload reverses again.
                    hot = cheap[:k] if i < 112 or i >= 240 else cheap[-k:]
                    x = rng.choice(hot) if rng.random() < 0.9 else rng.randrange(labels)
                elif kind == "scatter":
                    x = rng.randrange(k) if i % 3 else k + (i // 3) % (labels - k)
                else:
                    x = (i * (labels - 1)) % labels
                trace.append(x)
            yield f"{kind}_{seed}", sizes, k, tuple(trace)


def collect(binaries, output, temp, jobs, modes=MODES):
    rng = Random(115661)
    with output.open("x", encoding="utf8", newline="\n") as f:
        for job in jobs:
            order = list(modes)
            rng.shuffle(order)
            rows = {}
            for mode in order:
                r = run(binaries, job, mode, temp, meter=True)
                print(json.dumps(r, separators=(",", ":")), file=f, flush=True)
                rows[mode] = r
            a, b = rows["stock"], rows["control"]
            if a["picks"] != b["picks"] or total(a) != total(b):
                raise RuntimeError("check disabled selector control", job[0])
            print(job[0], *[total(rows[m]) for m in modes], flush=True)


if __name__ == "__main__":
    p = ArgumentParser()
    p.add_argument("binaries", type=Path)
    p.add_argument("output", type=Path)
    p.add_argument("--temp", type=Path)
    args = p.parse_args()
    collect(args.binaries, args.output, args.temp, panel())
