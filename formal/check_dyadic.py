"""Differential test of the actual Lean cache and finite-observation API."""
from collections import Counter
import hashlib
import random
import subprocess

from check_lsm import scenarios
from sim.dyadic import Controller, Projector, quotes
from sim.model import frames, score
from sim.exact import cover_dp


def check_dyadic(directory, lean, env, n, seed):
    rng = random.Random(seed)
    cases = []
    expected = []
    counts = Counter()
    modes = ("low", "high", "floor", "ceil")
    for index, trace in enumerate(scenarios(n, seed)):
        for lsm in (False, True):
            c, project = Controller(), Projector()
            keys = []
            rows = []
            path = []
            poses = []
            for i, (batch, f) in enumerate(zip(trace, frames(trace), strict=True)):
                keys.extend(item.key for item in batch)
                d = c.width(len(batch))
                options = [quotes(f.sizes, d, mode) for mode in modes]
                obs = [rng.choice(values) for values in zip(*options, strict=True)]
                for j, a in enumerate(obs):
                    original = f.sizes[j] * d
                    if abs(a-original) > 1:
                        raise AssertionError("invalid name")
                    counts["endpoint_quotes"] += int(abs(a-original) == 1)
                    counts["quotes"] += 1
                rows.append(" ".join(f"{k}:{v}" for k, v in zip(keys,obs,strict=True)) or ".")
                virtual = c.observe(obs, f.latest if lsm else None)
                actual = project.apply(f,virtual) if lsm else virtual
                for val, billed in zip(f.sizes,c.prices,strict=True):
                    if not val*d <= billed <= val*d + 2:
                        raise AssertionError("posted price outside error interval")
                poses.append((d, sorted(actual)))
                path.append(actual)
                counts["physical_steps" if lsm else "additive_steps"] += 1
                counts["overlap_steps"] += int(sum(s.bit_count() for s in actual)>len(keys))
            if lsm:
                paid = score(trace, path)
                if len(keys) <= 3 and len(trace) <= 10:
                    opt = cover_dp(trace).cost
                    if paid.cost > 5 * opt:
                        raise AssertionError((index,paid.cost,opt))
                    counts["opt_checks"] += 1
            cases.append(("L " if lsm else "R ")+";".join(rows))
            expected.append(poses)
            counts["traces"] += 1
    digest = hashlib.sha256()
    for start in range(0,len(cases),128):
        inputs = cases[start:start+128]
        out = subprocess.run([lean,"-j1","--run","PrecisionRunner.lean"],cwd=directory,env=env,
            input=("\n".join(inputs)+"\n").encode("ascii"),capture_output=True)
        if out.returncode:
            raise RuntimeError((out.stdout[-250:]+out.stderr[:1250]).decode(errors="replace"))
        heap = subprocess.run([lean,"-j1","--run","HeapRunner.lean"],cwd=directory,env=env,
            input=("\n".join(inputs)+"\n").encode("ascii"),capture_output=True)
        if heap.returncode or heap.stdout!=out.stdout:
            raise AssertionError(dict(index=start,heap_exit=heap.returncode,
                                      error=heap.stderr[:1200].decode(errors="replace")))
        counts["heap_traces"] += len(inputs)
        lines = out.stdout.decode("ascii").splitlines()
        for off,(line,target) in enumerate(zip(lines,expected[start:start+128],strict=True)):
            got = []
            for step in line.split(";"):
                grid, masks = step.split("|")
                got.append((int(grid),sorted(map(int,masks.split(","))) if masks else []))
            if got != target:
                raise AssertionError(dict(index=start+off,case=inputs[off],got=got,expected=target))
            digest.update((line+"\n").encode("ascii"))
    return dict(counts=counts,seed=seed,frames_sha256=digest.hexdigest())
