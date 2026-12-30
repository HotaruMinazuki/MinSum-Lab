"""Clean single-threaded replay of the fixed-weight threshold modules."""
from __future__ import annotations

import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
LEAN = ROOT / "tmp" / "toolchain" / "lean-4.19.0-windows" / "bin" / "lean.exe"
SOURCES = (HERE, ROOT / "formal", ROOT / "credit")
REQUIRED = {
    "Ticket.Threshold.three_positive",
    "Ticket.Threshold.three",
    "Ticket.Threshold.online_causal",
    "Ticket.Threshold.online_scale",
    "Ticket.Threshold.rational_causal",
    "Ticket.Threshold.Cursor.stream_three",
    "Ticket.Threshold.Cursor.causal",
    "Ticket.Threshold.Runs.stream_three",
    "Ticket.Threshold.Runs.causal",
}


def closure() -> dict[str, Path]:
    found: dict[str, Path] = {}

    def visit(name: str) -> None:
        if name in found or name in {"Std", "Init"}:
            return
        candidates = [d / f"{name}.lean" for d in SOURCES if (d / f"{name}.lean").is_file()]
        if len(candidates) != 1:
            raise ValueError((name, candidates))
        source = candidates[0]
        imports = re.findall(r"^import +([\w.]+)", source.read_text(encoding="utf8"), re.M)
        for dep in imports:
            visit(dep)
        found[name] = source

    for path in sorted(HERE.glob("TS*.lean")):
        visit(path.stem)
    return found


def main() -> None:
    files = closure()
    work = HERE / "work"
    work.mkdir(exist_ok=True)
    out = HERE / "threshold_full_lean.log"
    compiler = str(LEAN) if LEAN.is_file() else shutil.which("lean")
    if compiler is None:
        raise FileNotFoundError("Lean 4.19.0 required")
    with tempfile.TemporaryDirectory(dir=work) as folder, out.open(
        "w", encoding="utf8", newline="\n"
    ) as log:
        env = dict(os.environ, LEAN_PATH=folder)
        version = subprocess.check_output([compiler, "--version"], cwd=folder, env=env, text=True)
        print(version.strip(), file=log)
        if "4.19.0" not in version:
            raise ValueError(version)
        seen: set[str] = set()
        for name, path in files.items():
            raw = path.read_bytes()
            (Path(folder) / path.name).write_bytes(raw)
            proc = subprocess.run(
                [compiler, "-j1", "-o", name + ".olean", path.name],
                cwd=folder, env=env, encoding="utf8", errors="replace",
                stderr=subprocess.STDOUT, stdout=subprocess.PIPE,
            )
            print(f"[{path.relative_to(ROOT).as_posix()}] sha256={hashlib.sha256(raw).hexdigest()}", file=log)
            print(proc.stdout.strip(), file=log, flush=True)
            if proc.returncode or "sorryAx" in proc.stdout or "uses 'sorry'" in proc.stdout:
                raise RuntimeError((path.name, proc.returncode, proc.stdout[:800]))
            for theorem, axioms in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", proc.stdout):
                extra = set(axioms.split(", ")) - {"propext", "Classical.choice", "Quot.sound"}
                if extra:
                    raise ValueError((theorem, extra))
                seen.add(theorem)
        if REQUIRED - seen:
            raise RuntimeError(REQUIRED - seen)
        count = sum(p.parent == HERE for p in files.values())
        msg = f"PASS modules={len(files)} threshold={count} axioms_checked={len(seen)} required={len(REQUIRED)}"
        print(msg, file=log)
        print(msg)


if __name__ == "__main__":
    main()
