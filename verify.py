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


# The 325-module run sampled its Python driver at shutdown, after two edits.
# Verify BOTH exact byte strings. No substitute is accepted for a fresh report.
# See formal/REPORT_SOURCE.md. Bytes follow the same LF convention as source().
REPORT_325 = "264eac79db485e14bee116830533a865553bfee4e46667447befbc822dd24295"
LAUNCH_325 = "c965036518df5c9518763f54822435aded8e31dc6e86a0145babfdd252b8626d"
END_325 = "0087439da02d9f30bd2d1669460ad6179be7e762979ae06738191587e681dbe1"


def at_shutdown(driver):
    """Reproduce the two additions present when the old run read its source."""
    names = (
        "at_start retained every_host coverage cost_union single_lift charge_images "
        "transition host_path projected_mem projected_cover one_slot project_bill "
        "project_path cheap_step sibling first_touch geometric_step geometric_end "
        "rent_or_buy offline_error extract"
    ).split()
    reports = "".join('                 "Ticket.Short.' + name + '",\n' for name in names)
    before = b'PivotDrift OverflowBound").split()'
    after = b'PivotDrift OverflowBound TwoHost HostPath ShortBound").split()'
    mark = b'                 "Ticket.Pivot.lower",'
    if driver.count(before) != 1 or driver.count(mark) != 1:
        raise ValueError("unexpected 325-module driver structure")
    return driver.replace(before, after).replace(mark, reports.encode() + mark)


def verify_checks(path, data):
    """Return verified startup digests for comparison to a fresh execution."""
    hashes = dict(data["check_sha256"])
    driver = "formal/check.py"
    archive = (ROOT / "formal/full.json").resolve()
    if path.resolve() == archive:
        source("formal/full.json", REPORT_325)
        if hashes.get(driver) != END_325:
            raise ValueError("unexpected archived driver digest")
        launch = source(driver, LAUNCH_325)
        if sha256(at_shutdown(launch)).hexdigest() != hashes[driver]:
            raise ValueError("end-of-run source mismatch: " + driver)
        if len(data["modules"]) != 325 or {"TwoHost", "HostPath", "ShortBound"} & set(data["modules"]):
            raise ValueError("unexpected archive scope")
        if any(key.startswith("Ticket.Short.") for key in data["axioms"]):
            raise ValueError("unexpected short-instance report")
        print("325-module archive: driver at launch and shutdown both verified (see formal/REPORT_SOURCE.md).")
        hashes[driver] = LAUNCH_325
    for filename, expected in hashes.items():
        source(filename, expected)
    return hashes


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
    startup_checks = verify_checks(path, data)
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
    return {**data, "startup_checks": startup_checks}


def compare(archived, fresh):
    # The toolchain reports the local platform, and different build orders
    # may affect the names of compiler-generated implementation details.
    for key in ("mathlib_commit", "modules", "source_sha256", "manifest", "startup_checks", *SUITES):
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
    parser.add_argument("--open7", action="store_true", help="rerun the standard-library checks for Open 7")
    parser.add_argument("--history", action="store_true", help="verify Git blobs in a full clone")
    parser.add_argument("--fresh", type=Path, help="also compare a fresh full check.py report")
    args = parser.parse_args()
    archived = audit(ROOT/"formal"/"full.json")
    if args.fresh is not None:
        if args.fresh.resolve() == (ROOT / "formal/full.json").resolve():
            raise ValueError("use a separate fresh report")
        compare(archived, audit(args.fresh))
    sys.stdout.flush()
    cmd = [sys.executable, "-B"]
    subprocess.run(cmd + ["-m", "unittest", "sim.test_sim"], cwd=ROOT, check=True)
    if args.open7:
        suites = (
            "scheduling.patient_check",
            "scheduling.hidden_tree_check",
            "scheduling.singleton_tree_check",
            "scheduling.survival_tree_check",
            "scheduling.survival_policy_check",
            "scheduling.check_two_total",
            "sim.check_full_quote",
            "sim.check_five_frames",
            "sim.check_arrival_phases",
            "sim.check_action_game",
            "sim.check_batch_atoms",
            "sim.check_general_products",
        )
        for suite in suites:
            print(f"Checking {suite}", flush=True)
            subprocess.run(cmd + ["-m", suite], cwd=ROOT, check=True)
        print(f"Open 7 checks passed ({len(suites)} suites).", flush=True)
    if args.hard:
        for suite in ("sim.check_memoryless", "sim.check_overflow", "sim.check_pascal",
                      "sim.check_short_lower", "sim.check_expansion",
                      "sim.check_equal_wait", "sim.check_reductions",
                      "sim.check_three_slots", "sim.check_reset", "sim.check_four_equal",
                      "sim.check_four_slots", "sim.check_five_slots", "sim.check_six_slots",
                      "sim.check_spare_slot", "sim.check_seven_slots"):
            subprocess.run(cmd + ["-m", suite], cwd=ROOT, check=True)
    if args.incremental:
        for suite in ("sim.check_incremental", "sim.check_buckets"):
            subprocess.run(cmd + ["-m", suite], cwd=ROOT, check=True)
    flags = ["--history"] if args.history else []
    subprocess.run(cmd + ["evaluation/verify_outputs.py", *flags], cwd=ROOT, check=True)
    print("Offline audit passed.")


if __name__ == "__main__":
    main()
