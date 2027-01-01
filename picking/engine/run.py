"""Start one new process and one scratch database per policy per trace."""

import argparse
import json
from pathlib import Path
from random import Random
import subprocess
from tempfile import TemporaryDirectory

from ..replay import instances

ORIGINAL = ("stock", "control", "rr", "refined", "clock", "bias")
ADDED = ("guard", "adapt")
VALIDATE = ORIGINAL + ADDED


def cases():
    yield from instances()
    sizes = (128, 80, 144, 72, 96, 64, 112, 160)
    for seed in [42103, 92081, 61265]:
        for kind in ("flat", "skew", "drift"):
            rng = Random(seed)
            if kind == "flat":
                trace = tuple(rng.randrange(8) for _ in range(128))
            elif kind == "skew":
                trace = tuple(rng.choices(range(8), weights=[2, 1, 2, 1, 1, 19, 1, 1], k=128))
            else:
                trace = tuple((rng.randrange(3) + 3 * (i // 32)) % 8 for i in range(128))
            yield kind + "_" + str(seed), sizes, 3, trace


def holdout():
    """Larger layouts with disjoint seeds. All policies fixed before collection."""
    for seed in [129983, 189557, 259121, 309011]:
        layout = Random(seed)
        values = list(range(64, 161, 8))
        layout.shuffle(values)
        sizes = tuple(values[:12])
        for kind in ("uniform12", "weighted12", "moving12", "scan12", "periodic12"):
            rng = Random(seed)
            if kind == "uniform12":
                trace = tuple(rng.randrange(12) for _ in range(160))
            elif kind == "weighted12":
                trace = tuple(
                    rng.choices(
                        range(12), weights=[24, 12, 8, 6, 5, 4, 3, 3, 2, 2, 2, 2], k=160
                    )
                )
            elif kind == "moving12":
                trace = tuple((rng.randrange(5) + 5 * (i // 40)) % 12 for i in range(160))
            elif kind == "scan12":
                trace = tuple(
                    rng.randrange(4) if i % 4 else 4 + (i // 4) % 8 for i in range(160)
                )
            else:
                trace = tuple(i % 12 for i in range(160))
            yield kind + "_" + str(seed), sizes, 5, trace


def run(bindir, case, mode, temp=None, *, meter=False, plan=None):
    if (plan is not None) != (mode == "oracle") or (plan is not None and not meter):
        raise ValueError("future actions are restricted to the metered offline control")
    name, sizes, k, trace = case
    binary = "pick_stock" if mode in {"stock", "rr"} else "pick_lab"
    path = Path(bindir) / binary
    if path.with_suffix(".exe").is_file():
        path = path.with_suffix(".exe")
    policy = "mor" if mode in {"stock", "control"} else mode
    with TemporaryDirectory(dir=temp) as root:
        proc = subprocess.run(
            [
                str(path.resolve(strict=True)),
                str(Path(root).resolve() / "db"),
                policy,
                str(k),
                ",".join(map(str, sizes)),
                ",".join(map(str, trace)),
                *(["--meter"] if meter else []),
                *([",".join(map(str, plan))] if plan is not None else []),
            ],
            capture_output=True,
            timeout=200,
            check=False,
            text=True,
        )
        if proc.returncode:
            raise RuntimeError(
                (name, mode, proc.returncode, proc.stderr[-900:], proc.stdout[-200:])
            )
        result = json.loads(proc.stdout)
    if result["policy"] != policy:
        raise AssertionError("unexpected picker")
    result.update(case=name, cap=k, trace=trace, sizes=sizes, mode=mode)
    return result


def total(r):
    return r["flush"] + r["compaction"] + r["drain"]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("binaries", type=Path)
    ap.add_argument("output", type=Path)
    ap.add_argument("--temp", type=Path)
    ap.add_argument("--case")
    ap.add_argument("--suite", choices=["original", "added", "holdout"], default="original")
    args = ap.parse_args()
    jobs = list(holdout() if args.suite == "holdout" else cases())
    modes = {"original": ORIGINAL, "added": ADDED, "holdout": VALIDATE}[args.suite]
    if args.case:
        jobs = [j for j in jobs if j[0] == args.case]
        if len(jobs) != 1:
            raise ValueError("unknown case")
    rng = Random(11705)
    with args.output.open("x", encoding="utf8", newline="\n") as f:
        for job in jobs:
            order = list(modes)
            rng.shuffle(order)
            group = {}
            for mode in order:
                result = run(args.binaries, job, mode, args.temp)
                print(json.dumps(result, separators=(",", ":")), file=f, flush=True)
                group[mode] = result
            if "stock" in group:
                a, b = group["stock"], group["control"]
                if a["picks"] != b["picks"] or total(a) != total(b):
                    raise AssertionError("check disabled selector control")
            print(job[0], *[total(group[m]) for m in modes], flush=True)


if __name__ == "__main__":
    main()
