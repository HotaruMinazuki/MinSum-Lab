"""Reproducible finite experiments, always separating score and exact OPT."""
from __future__ import annotations

import argparse
import csv
import importlib
import json
import platform
from dataclasses import asdict
from fractions import Fraction
from pathlib import Path

from . import (
    POLICIES, AdaptiveBinary, AllMature, Binary, GreedyDual, MatureRent, PooledRent,
    newest_optimum, opt_cost, optimum, ratio, run, verify_kv_reads,
)
from .adversary import Evaluator, beam, exhaustive, mutate, shrink, stop_early
from .families import dynamic_cases, maturity_bad, pooled_bad, static_cases
from .model import Decay, KV, unpack


def stringify(x):
    if isinstance(x, Fraction):
        return str(x)
    if isinstance(x, (KV, Decay)):
        return asdict(x)
    raise TypeError(x)


def trial_json(z):
    return dict(asdict(z), ratio_decimal=float(z.ratio))


def policies(candidate=None):
    registered = {n: POLICIES[n] for n in ("adaptive", "binary", "pooled", "mature", "all_mature")}
    for spec in candidate or ():
        module, attr = spec.split(":", 1)
        registered[spec] = getattr(importlib.import_module(module), attr)
    return registered


def statistics(include_figure, stress, candidate):
    factories = policies(candidate)
    rows = []
    for dynamic, seqs in [(False, static_cases(include_figure=include_figure)),
                          (True, dynamic_cases(stress=stress))]:
        for label, seq in seqs:
            records = sum(len(unpack(x)) for x in seq)
            m = sum(bool(unpack(x)) for x in seq)
            large = label in ("sparse_stream", "moving_hot_and_cold")
            exact = None if large else (optimum(seq).cost if dynamic else opt_cost(seq))
            strict = None if large else (newest_optimum(seq).cost if dynamic else exact)
            is_kv = dynamic and all(isinstance(x, KV) for raw in seq for x in unpack(raw))
            for name, factory in factories.items():
                if label == "paper_D2" and name not in ("adaptive", "binary", *(candidate or ())):
                    continue
                trace = run(seq, factory(), lift=dynamic, keep=is_kv and not large)
                if trace.k is not None:
                    raise ValueError("specify a Min-Sum candidate, not a k-component policy")
                if is_kv and not large:
                    verify_kv_reads(seq, trace.covers)
                if exact is not None and trace.cost < exact:
                    raise AssertionError((label, trace, exact))
                if label == "paper_D2" and name == "adaptive" and trace.build != 4 * (2 ** 18):
                    raise AssertionError("Lemma 2.9 reproduction differs")
                metric = ratio(trace.cost, exact) if exact is not None else None
                rows.append(dict(model="KV" if is_kv else ("decreasing" if dynamic else "base"),
                                 family=label, policy=name, objective="minsum",
                                 n=len(seq), m=m, records=records, build=trace.build, read=trace.read,
                                 total=trace.cost, opt=exact, strict_nf_opt=strict,
                                 ratio=metric, ratio_decimal=float(metric) if metric is not None else None,
                                 max_components=trace.max_components, peak_build=trace.peak_build,
                                 births=trace.builds))
            if large or label in ("paper_D2", "uniform"):
                continue
            for k in (1, 2, 3):
                exact = optimum(seq, k).cost
                g = run(seq, GreedyDual(k))
                if not (exact <= g.cost <= k * exact):
                    raise AssertionError((label, k, g, exact))
                rows.append(dict(model="KV" if is_kv else ("decreasing" if dynamic else "base"),
                                 family=label, policy="greedy_dual", objective=f"k={k}: build",
                                 n=len(seq), m=m, records=records, build=g.build, read=g.read,
                                 total=g.cost, opt=exact, strict_nf_opt=newest_optimum(seq, k).cost,
                                 ratio=ratio(g.cost, exact), ratio_decimal=float(ratio(g.cost, exact)),
                                 max_components=g.max_components, peak_build=g.peak_build,
                                 births=g.builds))
    return rows


def searches(candidate):
    findings = {}
    for name, factory in policies(candidate).items():
        ev = Evaluator(factory)
        finite = exhaustive(ev)
        adapt = beam(ev)
        local = mutate(ev, adapt.xs, seed=783, steps=1000)
        prefix = stop_early(ev, local.xs)
        threshold = max(Fraction(1), prefix.ratio * Fraction(19, 20))
        smaller = shrink(prefix.xs, lambda xs: ev(xs).ratio >= threshold)
        minimal = all(ev(smaller[:i] + smaller[i+1:]).ratio < threshold for i in range(len(smaller)))
        if not minimal:
            raise AssertionError((threshold, smaller))
        findings[name] = {"exact_argmax": trial_json(finite), "beam": trial_json(adapt),
                          "mutation": trial_json(local), "best_stop": trial_json(prefix),
                          "threshold": threshold, "shrunk": trial_json(ev(smaller)),
                          "one_deletion_minimal": minimal, "calls_uncached": ev.evaluated}
    return dict(scope="PROVED finite exact argmax only; other searches are lower-bound witnesses",
                alphabet=[None, 0, 1, 4], lengths=[0, 6], cases=5461,
                beam=dict(width=24, depth=16, alphabet=[None, 0, 1, 3, 8, 64]),
                mutation=dict(seed=783, steps=1000, max_length=48), results=findings)


def bad_families():
    pooled, staggered = [], []
    for h in [4, 16, 64, 256, 1024]:
        xs = pooled_bad(h)
        a = run(xs, PooledRent(), keep=False)
        z = opt_cost(xs)
        if z != 3 * h + 1:
            raise AssertionError((h, z))
        pooled.append(dict(H=h, cost=a.cost, opt=z, ratio=ratio(a.cost, z), read=a.read, build=a.build))
    for n in [2, 4, 8, 16, 32]:
        w = n + 2
        xs = maturity_bad(n)
        a = run(xs, MatureRent(), keep=False)
        b = run(xs, AllMature(), keep=False)
        z = opt_cost(xs)
        if a != b or a.build != (n + 1) * n * w or a.read != n * (n + 1) // 2 + n * n * (w - 1):
            raise AssertionError((n, a, b))
        staggered.append(dict(n=n, w=w, cost=a.cost, opt=z, ratio=ratio(a.cost, z),
                              read=a.read, build=a.build))
    return dict(scope="DISPROVED constant guarantee for named rent candidates only",
                pooled=pooled, mature_and_all_mature=staggered)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--candidate", action="append", help="module:factory with the sim.Policy interface")
    ap.add_argument("--figure", action="store_true", help="include the 131072-step Lemma 2.9 example")
    ap.add_argument("--stress", action="store_true", help="add long dynamic streams without OPT")
    ap.add_argument("--output", type=Path, default=Path("sim/logs"))
    ap.add_argument("--only", choices=("search", "cases", "families", "all"), default="all")
    p = ap.parse_args()
    p.output.mkdir(parents=True, exist_ok=True)
    def log(name, data):
        (p.output / name).write_text(json.dumps(data, indent=2, default=stringify,
                                                ensure_ascii=False) + "\n", encoding="utf-8")
    if p.only in ("all", "families"):
        log("failures.json", bad_families())
        print("failure families checked", flush=True)
    if p.only in ("all", "search"):
        findings = searches(p.candidate)
        log("search.json", findings)
        for name, z in findings["results"].items():
            print(name, "finite exact", str(z["exact_argmax"]["ratio"]),
                  "seen", str(z["best_stop"]["ratio"]), flush=True)
    if p.only in ("all", "cases"):
        rows = statistics(p.figure, p.stress, p.candidate)
        with (p.output / "cases.csv").open("w", newline="", encoding="utf-8") as file:
            writer = csv.DictWriter(file, fieldnames=rows[0].keys())
            writer.writeheader()
            writer.writerows(rows)
        log("cases_meta.json", dict(python=platform.python_version(), rows=len(rows),
                                    figure=p.figure, stress=p.stress, random_seed=41027,
                                    candidates=p.candidate, status="PROVED finite execution only"))
        print(len(rows), "case rows", flush=True)


if __name__ == "__main__":
    main()
