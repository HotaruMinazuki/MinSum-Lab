"""Offline audit of the archive. Does not compile Lean or rerun engine benchmarks."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
MATHLIB = "c44e0c8ee63ca166450922a373c7409c5d26b00b"
ENTRY = {
    "Ticket.Threshold.Measured.deterministic_fixed",
    "Ticket.Threshold.Measured.deterministic",
    "Ticket.Threshold.Pieces.fixed_three",
    "Ticket.Threshold.Pieces.effective",
    "Ticket.Threshold.Pieces.resident",
    "Ticket.Threshold.Heads.causal",
    "Ticket.Threshold.Heads.nine",
    "Ticket.Machine.Whole.Count.count",
    "Ticket.Threshold.Pieces.block_five",
    "Ticket.Threshold.Cold.physical",
    "Ticket.Threshold.Cold.headed",
    "Ticket.Threshold.Cold.rounded",
    "Ticket.Threshold.Packing.rounded_cost",
    "Ticket.Threshold.Packing.seven",
    "Ticket.Threshold.Packing.billed",
    "Ticket.Threshold.Packing.headed",
    "Ticket.Threshold.Packing.rounded",
    "Ticket.Threshold.Prune.transition",
    "Ticket.External.permutation",
    "Ticket.Staged.on_time",
    "Ticket.Staged.bucket_bound",
    "Ticket.Staged.Publication.all_or_none",
    "Ticket.Staged.Reclaim.paid",
    "Ticket.Staged.forty_nine",
    "Ticket.Staged.forty_four",
    "Ticket.Staged.sixty_nine",
    "Ticket.Pivot.absorbed",
    "Ticket.Pivot.straddle",
    "Ticket.Pivot.per_column",
    "Ticket.Pivot.one_step",
    "Ticket.Pivot.prefix_bill",
    "Ticket.Overflow.sum_clock",
    "Ticket.Overflow.augmented",
    "Ticket.Overflow.hard_cap",
    "Ticket.Overflow.no_drop",
    "Ticket.Overflow.twice",
    "Ticket.Staged.Code.peak",
    "Ticket.LSM.Resident.measured",
}
SUITES = ("execution", "lsm", "dyadic", "threshold", "measured", "heads", "cold", "packed")


def source(name, expected):
    target = (ROOT/name).resolve()
    if not target.is_relative_to(ROOT) or not target.is_file():
        raise ValueError(name)
    body = target.read_bytes().replace(b"\r\n", b"\n")
    if sha256(body).hexdigest() != expected:
        raise ValueError("source mismatch: " + name)
    return body


def audit(path):
    data = json.loads(path.read_text(encoding="utf8"))
    assert "version 4.19.0," in data["version"]
    assert data["mathlib_commit"] == MATHLIB
    modules = data["modules"]
    manifest = data["manifest"]
    assert len(modules) == len(set(modules)) == len(manifest)
    assert [Path(name).stem for name in manifest] == modules
    digest = sha256()
    for filename, expect in manifest.items():
        raw = source(filename, expect)
        digest.update(Path(filename).name.encode() + b"\0" + raw)
    assert digest.hexdigest() == data["source_sha256"]
    for filename, expected in data["check_sha256"].items():
        source(filename, expected)
    replay = data["replay"]
    source("formal/ReplayProofs.lean", replay["driver_sha256"])
    assert set(modules) == set(replay["modules"])
    total = replay["total"]
    for name in ("declarations", "theorems", "duplicates", "compiler_only"):
        assert total[name] == sum(row[name] for row in replay["modules"].values())
    assert not total["duplicates"]
    axioms = data["axioms"]
    assert ENTRY <= set(axioms), ENTRY - set(axioms)
    assert all(set(row) <= {"propext", "Classical.choice", "Quot.sound"} for row in axioms.values())
    print("Lean archive:", len(modules), "modules,", total["declarations"], "declarations,",
          total["theorems"], "theorems,", len(axioms), "axiom reports")
    frames = [data["execution"]["frames"], data["lsm"]["counts"]["steps"],
              sum(data["dyadic"]["counts"][k] for k in ("additive_steps", "physical_steps")),
              *(data[name]["counts"]["frames"] for name in SUITES[3:])]
    assert all(n > 0 for n in frames)
    for key in SUITES:
        suite = data[key]
        stamp = suite["actions_sha256" if key in ("heads", "cold", "packed") else "frames_sha256"]
        assert len(bytes.fromhex(stamp)) == 32
    print("Archived differential checks:", sum(frames), "frames", dict(zip(SUITES, frames)))
    return data


def compare(archived, fresh):
    # The toolchain reports the local platform, and different build orders
    # may affect the names of compiler-generated implementation details.
    for key in ("mathlib_commit", "modules", "source_sha256", "manifest", "check_sha256", *SUITES):
        if archived[key] != fresh[key]:
            raise AssertionError("different field: " + key)
    for data in (archived, fresh):
        data["axioms"] = {name: set(v) for name, v in data["axioms"].items()}
    assert archived["axioms"] == fresh["axioms"], "axiom report changed"
    assert archived["replay"] == fresh["replay"], "kernel replay changed"
    print("Fresh proof report matches the archive.")


def main():
    if sys.version_info < (3, 11) or not __debug__:
        raise SystemExit("Use Python >=3.11 without -O.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--hard", action="store_true", help="rerun capacity, packing, equal-weight and input-reduction audits")
    parser.add_argument("--incremental", action="store_true", help="rerun both incremental implementations and compare the saved audits")
    parser.add_argument("--history", action="store_true", help="verify Git blobs in a full clone")
    parser.add_argument("--fresh", type=Path, help="also compare a fresh full check.py report")
    args = parser.parse_args()
    archived = audit(ROOT/"formal"/"full.json")
    if args.fresh is not None:
        compare(archived, audit(args.fresh))
    sys.stdout.flush()
    cmd = [sys.executable, "-B"]
    subprocess.run(cmd + ["-m", "unittest", "sim.test_sim"], cwd=ROOT, check=True)
    if args.hard:
        for suite in ("sim.check_memoryless", "sim.check_overflow", "sim.check_pascal",
                      "sim.check_short_lower", "sim.check_expansion",
                      "sim.check_equal_wait", "sim.check_reductions",
                      "sim.check_three_slots", "sim.check_reset", "sim.check_four_equal",
                      "sim.check_four_slots", "sim.check_five_slots", "sim.check_six_slots",
                      "sim.check_spare_slot"):
            subprocess.run(cmd + ["-m", suite], cwd=ROOT, check=True)
    if args.incremental:
        for suite in ("sim.check_incremental", "sim.check_buckets"):
            subprocess.run(cmd + ["-m", suite], cwd=ROOT, check=True)
    flags = ["--history"] if args.history else []
    subprocess.run(cmd + ["evaluation/verify_outputs.py", *flags], cwd=ROOT, check=True)
    print("Offline audit passed.")


if __name__ == "__main__":
    main()
