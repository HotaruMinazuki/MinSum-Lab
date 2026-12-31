"""Clean Lean build and independent controller cross-check. Python >= 3.11."""
from __future__ import annotations

import argparse
from collections import Counter
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import random
import re
import shutil
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
BASE = HERE.parent
sys.path.insert(0,str(BASE))
from sim.controller_vectors import cases
from sim.deadline import Deadline
from sim.model import members
from check_lsm import check_lsm
from check_dyadic import check_dyadic
from check_three import check_three
from check_measured import check_measured
from check_heads import check_heads

ORDER = ("Column Tickets Five Machine Order Funds Assembly Handoff "
         "Trajectory Issue Frame Snapshot Tick Grid Run RawInput Theorem Endpoint "
         "Magnify ZeroBlock Scale Rational Fractional Boundary Live Rotation Jump "
         "Accelerated Potential Events Meter Timed Work Versions Freeze LSMCost "
         "LSM Compact LSMStream Saving Margin Fuse Compress RoundGrid Split Dyadic Clipped "
         "PrecisionCache PrecisionFast PrecisionSupport PrecisionTable "
         "StackOrder StackCache StackStep StackJump StackLive StackPrecision "
         "Meld Drain HeapKeys HeapPool HeapStack HeapJump HeapScale HeapLive HeapWork HeapMeter HeapPrecision "
         "HeapTrace HeapTracePool HeapTraceStack HeapTraceLive "
         "HeapView HeapViewLSM HeapViewPrecision HeapViewCausal HeapTraceCount HeapTracePrecision "
         "HeapTraceScale HeapTraceGrid WholeStep WholePath WholeTimeline WholeResult WholeSurface "
         "WholeRouting Discard Reclaim Latest WholeRouted Width Batches Refresh Charged "
         "Retirement PhysicalInput WholeRepresentative RepresentativeInput ShadowController OracleScreen OracleLedger "
         "Runner LSMRunner PrecisionRunner HeapRunner").split()
STD_ROOTS = ("StageQueue CoverCode PrunePool OnlyBatch FileSurface DescriptorRunner CurrentCausal Resident QuoteGrid TrimRunner HeadsRunner TSCDriver IntactPath GuardMetadata ThresholdRunner CurrentPrefix").split()
REAL = ("Approx RealFive Precision Effective Algorithm MainResult Heaped Coordinate Blocks "
        "QuickResult Reclaimed Optimal InputIO IoOptimal RouteIO DescriptorIO PhysicalPrice CurrentIO "
        "PhysicalPayload ThresholdReal OneQuote FractionThree Nine BalanceGrid Balance BalancePhysical MeterPrice MeterExact MeterResident MeterStream MeterIO MeterDisk MeterFast FilePadding FileIO FilePhysical "
        "BatchPad BatchStream BatchBound BatchLift BatchDisk FreeAnswers FreeMiss FreeTrace "
        "LaneEDF WindowMass LaneLoad StageBill WeightedWords BiasedCost PeakTraffic Publication Pivot PivotDrift OverflowBound").split()
REQUIRED = {"Ticket.Staged.Reclaim.paid", "Ticket.Staged.Reclaim.paced",
            "Ticket.Threshold.Prune.transition", "Ticket.Threshold.Prune.safe",
            "Ticket.Threshold.Prune.after_cut", "Ticket.Threshold.Prune.savings",
            "Ticket.Machine.Whole.Count.lean_step", "Ticket.Threshold.Changing.deposit_grid",
            "Ticket.Machine.Whole.Count.count", "Ticket.Machine.Whole.Count.comparison",
            "Ticket.Machine.Whole.Count.projected", "Ticket.Machine.Raw.five_fixed", "Ticket.Machine.Raw.five_decreasing",
            "Ticket.Machine.one_tick","Ticket.Machine.causal","Ticket.Machine.five_grid",
            "Ticket.LSM.projection","Ticket.LSM.comparison","Ticket.LSM.causal",
            "Ticket.LSM.five","Ticket.Machine.Raw.rational_endpoint",
            "Ticket.Machine.Raw.Fractional.five","Ticket.Machine.Raw.Fractional.stream_causal",
            "Ticket.LSM.Stream.five","Ticket.LSM.Stream.causal","Ticket.Compact.extract",
            "Ticket.Machine.Jump.segment_eq","Ticket.Machine.Raw.Fractional.accelerated_five",
            "Ticket.Machine.Raw.Fractional.timed_bound","Ticket.Machine.Raw.Fractional.volume_bound",
            "Ticket.Machine.Saving.margin", "Ticket.Dyadic.room", "Ticket.Fuse.rounded_lsm",
            "Ticket.Dyadic.Cached.raw_eq", "Ticket.Dyadic.Cached.projected_eq",
            "Ticket.Dyadic.Cached.raw_causal", "Ticket.Dyadic.Cached.projected_causal",
            "Ticket.Machine.Stack.five","Ticket.Dyadic.Stacked.raw_eq","Ticket.Dyadic.Stacked.projected_eq",
            "Ticket.Machine.Split.grid","Ticket.Machine.Split.rounded_lsm",
            "Ticket.Machine.Leftist.comparisons","Ticket.Machine.Leftist.update_eq",
            "Ticket.Machine.Leftist.block_eq","Ticket.Machine.Leftist.next_eq",
            "Ticket.Machine.Leftist.five","Ticket.Dyadic.Heaped.raw_eq",
            "Ticket.Dyadic.Heaped.projected_eq", "Ticket.Machine.Leftist.Cost.linear_melds",
            "Ticket.Machine.Leftist.View.expose_visits", "Ticket.Dyadic.Quick.causal",
            "MinSum.Intervals.certificate", "MinSum.Intervals.coefficient",
            "MinSum.Intervals.twelve", "Ticket.Machine.Leftist.Trace.nonempty",
            "Ticket.Machine.Leftist.Trace.comparisons",
            "Ticket.Dyadic.Trace.same", "Ticket.Dyadic.Trace.paid_bound",
            "Ticket.Dyadic.Trace.key_bound","Ticket.Dyadic.Trace.call_bound",
            "Ticket.Dyadic.Trace.controller","Ticket.Machine.Whole.quick_path",
            "Ticket.Machine.Whole.quick_lsm","Ticket.LSM.Surface.latest",
            "Ticket.LSM.Surface.Routed.realize","Ticket.LSM.Surface.Routed.no_revival",
            "Ticket.Machine.Retirement.conservation","Ticket.Machine.Retirement.physical_le",
            "Ticket.Machine.Retirement.raw_le","Ticket.Dyadic.Latest.certified",
            "Ticket.Dyadic.Latest.causal","Ticket.Dyadic.Latest.width",
            "Ticket.Dyadic.Latest.by_batch","Ticket.Dyadic.Latest.forced_versions",
            "Ticket.LSM.Surface.Grouping.realize", "Ticket.Machine.Retirement.representative_le",
            "Ticket.Dyadic.Shadow.aligned", "Ticket.Dyadic.Shadow.causal",
            "Ticket.Threshold.Changing.keeps", "Ticket.Threshold.Changing.interval",
            "Ticket.Threshold.Changing.certified", "Ticket.Threshold.Pieces.aligned",
            "Ticket.Threshold.Pieces.shadow_causal", "Ticket.Threshold.Pieces.tasks_eq",
            "Ticket.Threshold.Pieces.disk_ok", "Ticket.Threshold.Pieces.charges",
            "Ticket.Threshold.Heads.Sync.next", "Ticket.Threshold.Heads.run_eq",
            "Ticket.Threshold.Heads.causal", "Ticket.Threshold.Pieces.compact_eq", "Ticket.Threshold.Changing.boundary_scale",
            "Ticket.Threshold.Pieces.lift_grid", "Ticket.Threshold.Pieces.grid_step",
            "Ticket.Threshold.Pieces.stream_eq", "Ticket.Threshold.Pieces.refresh_eq",
            "Ticket.Threshold.Pieces.issue_eq", "Ticket.Threshold.Pieces.run_eq",
            "Ticket.Threshold.Pieces.fixed_eq", "Ticket.Threshold.Pieces.lsm_eq",
            "Ticket.Threshold.Changing.fixed_round", "Ticket.Threshold.Changing.dynamic_round",
            "Ticket.Threshold.Changing.plan_causal", "Ticket.Threshold.Changing.priced_causal",
            "Ticket.Threshold.Changing.four", "Ticket.Threshold.Changing.separate",
            "Ticket.Threshold.Changing.projected_causal", "Ticket.Threshold.Changing.projected",
            "Ticket.Threshold.Changing.causal", "Ticket.Threshold.IntactScan.stream", "Ticket.Threshold.three", "Ticket.Threshold.online_causal", "Ticket.Threshold.online_scale",
            "Ticket.Threshold.rational_causal", "Ticket.Threshold.Cursor.stream_three",
            "Ticket.Threshold.Runs.stream_three", "Ticket.Threshold.Runs.causal", "Ticket.LSM.Guarded.certified", "Ticket.LSM.Guarded.memory",
            "Ticket.Threshold.Cursor.causal", "Ticket.Threshold.Once.grid", "Ticket.Threshold.Once.causal",
            "Ticket.Threshold.Once.reserve", "Ticket.LSM.Resident.covers", "Ticket.LSM.Resident.same_heads",
            "Ticket.LSM.Descriptor.exact_cost", "Ticket.LSM.Current.run_eq", "Ticket.LSM.Current.agree", "Ticket.LSM.Current.causal"}
REAL_REQUIRED = {"Ticket.Staged.edf",
                 "Ticket.Staged.mass",
                 "Ticket.Staged.source_prefix",
                 "Ticket.Staged.carried",
                 "Ticket.Staged.bucket_bound",
                 "Ticket.Staged.window_cost",
                 "Ticket.Staged.on_time",
                 "Ticket.Staged.delay",
                 "Ticket.Staged.geometric",
                 "Ticket.Staged.staged_bill",
                 "Ticket.Staged.forty_nine",
                 "Ticket.Staged.forty_four",
                 "Ticket.Staged.sixty_nine",
                 "Ticket.Staged.Code.biased_kraft",
                 "Ticket.Staged.Code.peak",
                 "Ticket.Staged.Publication.advance",
                 "Ticket.Staged.Publication.all_or_none",
                 "Ticket.Pivot.lower",
                 "Ticket.Pivot.picked",
                 "Ticket.Pivot.absorbed",
                 "Ticket.Pivot.straddle",
                 "Ticket.Pivot.normalized",
                 "Ticket.Pivot.per_column",
                 "Ticket.Pivot.forward",
                 "Ticket.Pivot.one_step",
                 "Ticket.Pivot.prefix_bill",
                 "Ticket.Overflow.sum_clock",
                 "Ticket.Overflow.loss_at_row",
                 "Ticket.Overflow.loss_at_life",
                 "Ticket.Overflow.partial_time",
                 "Ticket.Overflow.bounded_time",
                 "Ticket.Overflow.augmented",
                 "Ticket.Overflow.hard_cap",
                 "Ticket.Overflow.no_drop",
                 "Ticket.Overflow.twice",
                 "Ticket.Staged.Publication.compressed_disjoint",
                 "Ticket.External.compress", "Ticket.External.many",
                 "Ticket.External.quarter", "Ticket.External.permutation",
                 "Ticket.Threshold.Packing.local_bill", "Ticket.Threshold.Packing.paid",
                 "Ticket.Threshold.Packing.charge_from", "Ticket.Threshold.Packing.budget",
                 "Ticket.Threshold.Packing.rounded_cost", "Ticket.Threshold.Packing.seven",
                 "Ticket.Threshold.Packing.identical_path", "Ticket.Threshold.Packing.freeze_path",
                 "Ticket.Threshold.Packing.current", "Ticket.Threshold.Packing.billed",
                 "Ticket.Threshold.Packing.headed", "Ticket.Threshold.Packing.rounded",
                 "Ticket.Threshold.Pieces.few", "Ticket.Threshold.Pieces.padding",
                 "Ticket.Threshold.Pieces.block_five", "Ticket.Blocks.count_padding",
                 "Ticket.Threshold.Cold.account", "Ticket.Threshold.Cold.budget",
                 "Ticket.Threshold.Cold.retirement", "Ticket.Threshold.Cold.physical",
                 "Ticket.Threshold.Cold.transfer", "Ticket.Threshold.Cold.rounded",
                 "Ticket.Threshold.Cold.headed", "Ticket.Continuum.five_fixed","Ticket.Continuum.five_lsm",
                 "Ticket.Continuum.five_decreasing","Ticket.Continuum.causal",
                 "Ticket.Dyadic.possible", "Ticket.Dyadic.compare",
                 "Ticket.Dyadic.five_fixed", "Ticket.Dyadic.five_decreasing",
                 "Ticket.Dyadic.five_lsm", "Ticket.Dyadic.cached_five",
                 "Ticket.Dyadic.cached_lsm", "Ticket.Dyadic.response_causal",
                 "Ticket.MinSum.online_controller", "Ticket.MinSum.deterministic_five",
                 "Ticket.Dyadic.Heaped.five","Ticket.Dyadic.Heaped.causal",
                 "Ticket.Dyadic.coordinates","Ticket.Dyadic.integer_read",
                 "Ticket.Blocks.padded","Ticket.Blocks.six",
                 "Ticket.Dyadic.Quick.five_real","Ticket.Dyadic.Quick.padded",
                 "Ticket.Dyadic.Latest.five","Ticket.Dyadic.Latest.padded",
                 "Ticket.Dyadic.Latest.optimal","Ticket.Machine.Retirement.raw",
                 "Ticket.Machine.Retirement.latest","Ticket.Dyadic.Latest.optimal_io",
                 "Ticket.Machine.Retirement.routed","Ticket.Machine.Retirement.selected",
                 "Ticket.LSM.Descriptor.external","Ticket.LSM.Descriptor.refresh",
                 "Ticket.LSM.Current.bounds","Ticket.LSM.Current.eleven","Ticket.LSM.Current.exact_refresh",
                 "Ticket.LSM.Resident.transfer","Ticket.LSM.Resident.five","Ticket.LSM.Resident.multiset",
                 "Ticket.Threshold.RealPrice.deterministic", "Ticket.Threshold.RealPrice.causal",
                 "Ticket.Threshold.RealPrice.three", "Ticket.Threshold.Once.effective",
                 "Ticket.Threshold.FractionThree.stream", "Ticket.Threshold.FractionThree.observed",
                 "Ticket.Threshold.Cold.nine", "Ticket.Threshold.Cold.routed",
                 "Ticket.Threshold.Balanced.deterministic", "Ticket.Threshold.Balanced.always_online",
                 "Ticket.Threshold.Balanced.decreasing", "Ticket.Threshold.Balanced.lsm",
                 "Ticket.LSM.Resident.balanced_cost", "Ticket.LSM.Resident.balanced_causal",
                 "Ticket.Threshold.Measured.deterministic_fixed", "Ticket.Threshold.Measured.deterministic",
                 "Ticket.Threshold.Measured.fixed_three", "Ticket.Threshold.Measured.causal",
                 "Ticket.Threshold.Measured.effective", "Ticket.Threshold.Measured.lsm",
                 "Ticket.LSM.Resident.measured", "Ticket.Threshold.Pieces.response_eq",
                 "Ticket.Threshold.Pieces.fixed_three", "Ticket.Threshold.Pieces.causal",
                 "Ticket.Threshold.Pieces.effective", "Ticket.Threshold.Pieces.resident",
                 "Ticket.Threshold.Pieces.block_six", "Ticket.Threshold.Pieces.retirement",
                 "Ticket.Threshold.Pieces.disk_nine", "Ticket.Threshold.Pieces.headed_nine",
                 "Ticket.Threshold.Pieces.live_real", "Ticket.Threshold.Heads.verified",
                 "Ticket.Threshold.Heads.nine", "Ticket.Threshold.Heads.headed"}
MATHLIB_REV = "c44e0c8ee63ca166450922a373c7409c5d26b00b"
ALLOWED = {"propext","Classical.choice","Quot.sound"}


def proof_sources(extended,with_mathlib):
    """Find local extras only in the named source directories.

    Each module is flat. Stop on a duplicate stem or on imports from outside
    the project, Init, Std and (with --mathlib) the pinned Mathlib.
    """
    src={}
    for mod in ORDER:
        f=mod+".lean"
        src[mod] = HERE/f if (HERE/f).is_file() else BASE/"credit"/f
    # Include all transitive imports of the primary executable endpoints.
    # Demos and independent explorations remain opt-in via --all-local.
    missing = set(STD_ROOTS)-src.keys()
    while missing:
        mod = min(missing)
        missing.remove(mod)
        if not re.fullmatch("[a-zA-Z0-9_]+",mod):
            raise RuntimeError("unexpected project module "+mod)
        candidates = [BASE/d/(mod+".lean") for d in ("formal","credit","scheduling","bounds")]
        found = [f for f in candidates if f.is_file()]
        if len(found)!=1:
            raise RuntimeError("expected exactly one source for "+mod)
        src[mod]=found[0]
        imports=set(re.findall(r"^import +([\w.]+)",found[0].read_text(encoding="utf8"),re.M))
        missing.update(imports-{"Init","Std"}-src.keys())
    if extended:
        roots="formal sim bounds construct credit decline scheduling".split()
        files=[f for d in roots for f in sorted((BASE/d).rglob("*.lean"))
               if f.parent==BASE/d or (d=="decline" and f.parent.name in {"general","cold","lightest"})]
        for f in files:
            if f==HERE/"ReplayProofs.lean":
                continue
            if f.stem in src and src[f.stem]!=f:
                raise RuntimeError("duplicate module "+f.name)
            if not re.fullmatch("[a-zA-Z0-9_]+",f.stem):
                raise RuntimeError("unexpected module "+f.name)
            src[f.stem]=f
    completed = set(ORDER)
    waiting=set(src)-completed
    deps = {k:set(re.findall(r"^import +([\w.]+)",src[k].read_text(encoding="utf8"),re.M))
              - {"Init","Std"} for k in waiting}
    modules=ORDER[:]
    while waiting:
        ready=sorted(k for k in waiting if deps[k]<=completed)
        if not ready:
            raise RuntimeError("incomplete dependencies "+str({k:deps[k]-completed for k in waiting}))
        modules.extend(ready)
        waiting.difference_update(ready)
        completed.update(ready)
    if with_mathlib:
        real=list(REAL)
        unexpected={f.stem for f in (BASE/"real").glob("*.lean")}-set(real)
        if extended and unexpected:
            raise RuntimeError("add real sources to REAL: "+str(unexpected))
        for mod in real:
            if mod in src:
                raise RuntimeError("duplicate module "+mod)
            src[mod]=BASE/"real"/(mod+".lean")
        modules+=real
    return modules,src


def controller_cases(n,seed,full):
    for i,weights in enumerate(cases()):
        if not full and i==12:
            break
        values = []
        rows = []
        for w in weights:
            if w:
                values.append(w)
            rows.append(tuple(values))
        yield "shared",1,rows
    yield "corners",3,[(),(0,0),(0,0),(0,0,11,13),(0,0,1,2),(0,0,0,0)]
    for q in (1,2,3,5,7):
        for r in ([0,1,1,1,3],[5,3,2,5],[0,0,9,0,1,2,0],[4,2,24,8,2,0]):
            yield "corners",q,[tuple(r[:i+1]) for i in range(len(r))]+[tuple(r)]*8
    rng = random.Random(seed)
    for i in range(n):
        vals = []
        rows = []
        q = rng.choice((1,2,3,4,5,7,13))
        for _ in range(1+rng.randrange(36)):
            if vals and rng.randrange(5):
                for _ in range(1+rng.randrange(min(5,len(vals)))):
                    j=rng.randrange(len(vals))
                    vals[j]=rng.randint(0,vals[j])
            for _ in range(rng.choice((0,0,0,1,1,1,2,3))):
                vals.append(rng.choice((0,1,2,3,5,7,8,11,19,23,59,127,q*rng.randrange(200))))
            rows.append(tuple(vals))
        yield "dynamic",q,rows
        if i%16==0:
            yield "refined",q*3,[tuple(3*v for v in row) for row in rows]


def cross_check(directory,lean,env,n,seed,full):
    inputs = []
    expected = []
    counts = Counter()
    previous = None
    for idx,(kind,q,rows) in enumerate(controller_cases(n,seed,full)):
        d=Deadline()
        count=0
        inputs.append(f"@{q}")
        counts[kind+"_traces"]+=1
        frames=[]
        for t,row in enumerate(rows,1):
            now=len(row)
            batch=(1<<now)-(1<<count)
            inputs.append(" ".join(map(str,row)) or ".")
            def price(mask):
                total=sum(row[b.bit_length()-1] for b in members(mask))
                return total if q==1 else Fraction(total,q)
            d.advance(t,batch,price)
            frame=tuple(sorted(d.files))
            expected.append((idx,t,frame))
            frames.append(frame)
            counts[kind+"_frames"]+=1
            counts["ticks"]+=q
            count=now
        if kind=="refined" and frames!=previous:
            raise AssertionError("rational parameterization changed simulation")
        previous=frames
    # Lean's interpreted repeat loop retains a stack frame per input line on
    # some platforms. Restart only at a full reset, never inside a trace.
    splits = [0]
    for i,line in enumerate(inputs):
        if line.startswith("@") and i-splits[-1] >= 4096:
            splits.append(i)
    splits.append(len(inputs))
    lines = []
    for i,j in zip(splits,splits[1:]):
        got=subprocess.run([lean,"-j1","--run","Runner.lean"],cwd=directory,env=env,
            input=("\n".join(inputs[i:j])+"\n").encode(),capture_output=True)
        if got.returncode:
            raise RuntimeError(got.stderr[:1500].decode(errors="replace"))
        lines.extend(got.stdout.decode("ascii").splitlines())
    digest=hashlib.sha256()
    for (idx,t,frame),line in zip(expected,lines,strict=True):
        actual=tuple(sorted(map(int,line.split())))
        if actual!=frame:
            raise AssertionError(dict(case=idx,t=t,lean=actual,python=frame))
        digest.update((" ".join(map(str,actual))+"\n").encode("ascii"))
    return dict(counts=counts,frames=len(lines),seed=seed,frames_sha256=digest.hexdigest())


def mathlib_paths(lean, path):
    """Use modules from a prebuilt mathlib checkout. Never update the checkout."""
    root = path.resolve(strict=True)
    lake = Path(lean).with_name("lake.exe" if os.name == "nt" else "lake")
    env = dict(os.environ, LEAN_PATH="")
    env["PATH"] = str(lake.parent) + os.pathsep + env.get("PATH","")
    cmd = [str(lake), "env", sys.executable, "-c",
           "import os,json;print(json.dumps([os.path.abspath(s) for s in "
           "os.environ['LEAN_PATH'].split(os.pathsep) if s]))"]
    paths = json.loads(subprocess.check_output(cmd, env=env, cwd=root))
    rev = subprocess.check_output(["git","rev-parse","HEAD"], cwd=root).decode().strip()
    if rev != MATHLIB_REV:
        raise RuntimeError("mathlib expected "+MATHLIB_REV+", got "+rev)
    return paths, rev


def build_graph(modules, deps, jobs, compile_one):
    """Submit a module only after every local import completed successfully."""
    pending = dict.fromkeys(modules)
    finished = set()
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        running = {}
        while pending or running:
            for mod in list(pending):
                if len(running) >= jobs:
                    break
                if deps[mod] <= finished:
                    running[pool.submit(compile_one, mod)] = mod
                    del pending[mod]
            if not running:
                raise RuntimeError("missing or cyclic dependencies " + str(list(pending)))
            ready, _ = wait(running, return_when=FIRST_COMPLETED)
            for task in ready:
                mod = running.pop(task)
                yield mod, task.result()
                finished.add(mod)


def replay(work, lean, env, modules, jobs):
    """Repeat kernel checking in a fresh process with each module's own imports."""
    driver = "ReplayProofs.lean"
    raw = (HERE/driver).read_bytes().replace(b"\r\n",b"\n")
    (Path(work)/driver).write_bytes(raw)
    counts = {}
    labels = ("declarations","theorems","duplicates","compiler_only")

    def check_one(task):
        idx,mod = task
        args = [lean, "-j1", "--run", driver, mod, *modules[:idx]]
        out = subprocess.run(args, cwd=work, env=env, capture_output=True)
        log = (out.stdout+out.stderr).decode("utf-8", errors="replace").strip()
        parts = log.split()
        if out.returncode or parts[:2] != ["REPLAY",mod] or len(parts) != 6:
            raise RuntimeError("replay "+mod+"\n"+log)
        return mod,dict(zip(labels,map(int,parts[2:]),strict=True))

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for mod,record in pool.map(check_one, enumerate(modules)):
            counts[mod]=record
            print("replayed",mod,flush=True)
    total = {k:sum(v[k] for v in counts.values()) for k in labels}
    return dict(driver_sha256=hashlib.sha256(raw).hexdigest(), total=total, modules=counts)


def main():
    p=argparse.ArgumentParser()
    p.add_argument("--lean",default="lean")
    p.add_argument("--jobs",type=int,default=1,choices=range(1,9))
    p.add_argument("--heads",type=int,default=60)
    p.add_argument("--measured",type=int,default=120)
    p.add_argument("--threshold",type=int,default=250)
    p.add_argument("--random",type=int,default=800)
    p.add_argument("--lsm",type=int,default=400)
    p.add_argument("--dyadic",type=int,default=400)
    p.add_argument("--replay",action="store_true",help="also replay .olean declarations in the Lean kernel")
    p.add_argument("--mathlib",type=Path,help="prebuilt mathlib4 v4.19.0 source directory")
    p.add_argument("--all-local",action="store_true",help="also compile local demos and companion proofs")
    p.add_argument("--seed",type=int,default=963829)
    p.add_argument("--short",action="store_true",help="use only 12 of the fixed traces")
    p.add_argument("--output",type=Path)
    args=p.parse_args()
    raw=shutil.which(args.lean)
    if not raw:
        raise RuntimeError("lean executable not found")
    lean=str(Path(raw).absolute())
    proofs={}
    digest=hashlib.sha256()
    modules,source_paths = proof_sources(args.all_local,bool(args.mathlib))
    manifest={}
    required = REQUIRED | (REAL_REQUIRED if args.mathlib else set())
    paths, rev = mathlib_paths(lean,args.mathlib) if args.mathlib else ([],None)
    with tempfile.TemporaryDirectory(dir=HERE) as work:
        env=dict(os.environ,LEAN_PATH=work)
        version=subprocess.check_output([lean,"--version"],env=env,cwd=work).decode().strip()
        print(version,flush=True)
        if "version 4.19.0," not in version:
            raise RuntimeError("use the Lean 4.19.0 release")
        deps={}
        for mod in modules:
            file=mod+".lean"
            source=source_paths[mod]
            raw=source.read_bytes().replace(b"\r\n",b"\n")
            rel=str(source.relative_to(BASE).as_posix())
            manifest[rel]=hashlib.sha256(raw).hexdigest()
            digest.update(file.encode()+b"\0"+raw)
            (Path(work)/file).write_bytes(raw)
            deps[mod] = {p for p in re.findall(r"^import +([\w.]+)",raw.decode(),re.M) if p in modules}
        extended = dict(env, LEAN_PATH=os.pathsep.join([work, *paths]))

        def compile_one(mod):
            file=mod+".lean"
            settings=extended if mod in REAL else env
            out=subprocess.run([lean,"-j1","-o",mod+".olean",file],cwd=work,
                               env=settings,capture_output=True)
            log=(out.stdout+out.stderr).decode("utf-8",errors="replace")
            if out.returncode or any(w in log for w in ("sorryAx","warning:","error:")):
                raise RuntimeError(file+"\n"+log)
            return log

        for mod,log in build_graph(modules, deps, args.jobs, compile_one):
            for name,axs in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",log):
                axioms=[v.strip() for v in axs.split(",") if v.strip()]
                if set(axioms)-ALLOWED:
                    raise RuntimeError("unexpected axiom in "+name+": "+str(axioms))
                if name in proofs and set(proofs[name])!=set(axioms):
                    raise RuntimeError("conflicting axiom lists for "+name)
                proofs[name]=axioms
            for name in re.findall(r"'([^']+)' does not depend on any axioms",log):
                if proofs.get(name):
                    raise RuntimeError("conflicting axiom lists for "+name)
                proofs[name]=[]
            print("checked",mod,flush=True)
        env=extended
        kernel = replay(work,lean,env,modules,args.jobs) if args.replay else None
        env['LEAN_PATH']=work
        if missing:=required-proofs.keys():
            raise RuntimeError("missing axiom reports "+str(missing))
        result=cross_check(work,lean,env,args.random,args.seed,not args.short)
        physical=check_lsm(work,lean,env,args.lsm,args.seed+1)
        finite=check_dyadic(work,lean,env,args.dyadic,args.seed+2)
        threshold=check_three(work,lean,env,args.threshold,args.seed+3)
        measured=check_measured(work,lean,env,args.measured,args.seed+4)
        heads=check_heads(work,lean,env,args.heads,args.seed+5)
        cold=check_heads(work,lean,env,args.heads,args.seed+6,mode="broad")
        packed=check_heads(work,lean,env,args.heads,args.seed+7,mode="packed")
    checks = ["formal/check.py","formal/check_lsm.py","formal/check_dyadic.py","formal/check_three.py","formal/check_measured.py","formal/check_heads.py"]
    loaded={Path(module.__file__).resolve() for key,module in tuple(sys.modules.items())
            if (key=="sim" or key.startswith("sim.")) and getattr(module,"__file__",None)}
    checks += [p.relative_to(BASE).as_posix() for p in sorted(loaded)]
    sources = {k:hashlib.sha256((BASE/k).read_bytes().replace(b"\r\n",b"\n")).hexdigest()
               for k in checks}
    report=dict(version=version,mathlib_commit=rev,modules=modules,source_sha256=digest.hexdigest(),
                manifest=manifest,check_sha256=sources,
                axioms=dict(sorted(proofs.items())),replay=kernel,execution=result,lsm=physical,dyadic=finite,
                threshold=threshold,measured=measured,heads=heads,cold=cold,packed=packed)
    print(json.dumps(result,indent=2))
    print(json.dumps(physical,indent=2))
    print(json.dumps(finite,indent=2))
    print(json.dumps(threshold,indent=2))
    print(json.dumps(measured,indent=2))
    print(json.dumps(heads,indent=2))
    print(json.dumps(cold,indent=2))
    print(json.dumps(packed,indent=2))
    if args.output:
        args.output.write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8")


if __name__=="__main__":
    main()
