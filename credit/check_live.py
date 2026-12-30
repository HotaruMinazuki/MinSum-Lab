"""Build the live scheduler and all causality, scale and loop-count proofs.
Run from any directory with Python 3.11+. Everything generated is local.
"""
from __future__ import annotations
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parent / 'formal'
CHAIN = """Column Tickets Five Machine Order Funds Assembly Handoff
Trajectory Issue Frame Snapshot Tick Grid Run RawInput Theorem
Endpoint Magnify ZeroBlock Scale Rational Fractional Boundary Live
Rotation Jump Accelerated Potential Events Meter Timed Work""".split()
EXAMPLES = """Examples EndpointDemo RationalDemo FractionalDemo
LiveDemo AcceleratedDemo TimedDemo WorkDemo""".split()
REQUIRED = {
    'Ticket.Path.faithful', 'Ticket.Path.grid_bridge', 'Ticket.Path.sample_total',
    'Ticket.Machine.Harvest.receipt_legal', 'Ticket.Machine.Raw.five_decreasing',
    'Ticket.Machine.Raw.dynamic_endpoint', 'Ticket.Machine.online_scale',
    'Ticket.Machine.Raw.rational_endpoint', 'Ticket.Machine.Scale.finish_scale',
    'Ticket.Machine.Raw.Fractional.stream_causal',
    'Ticket.Machine.Raw.Fractional.onlineFees_five',
    'Ticket.Machine.Jump.segment_eq',
    'Ticket.Machine.Raw.Fractional.accelerated_five',
    'Ticket.Machine.Raw.Fractional.accelerated_causal',
    'Ticket.Machine.Jump.jumps_bound',
    'Ticket.Machine.Raw.Fractional.timed_bound',
    'Ticket.Machine.Raw.Fractional.linear_rounds',
    'Ticket.Machine.Raw.Fractional.linear_actions',
    'Ticket.Machine.Raw.Fractional.volume_bound',
}
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}

def build(lean: str, output: Path) -> None:
    exe = shutil.which(lean)
    if exe is None:
        raise FileNotFoundError(f'Lean executable {lean!r} not found')
    exe = str(Path(exe).resolve())
    axioms = {}
    examples = {}
    digest = hashlib.sha256()
    with tempfile.TemporaryDirectory(prefix='lean_check_', dir=HERE) as tmp:
        workspace = Path(tmp)
        env = dict(os.environ, LEAN_PATH=tmp)
        version = subprocess.check_output([exe,'--version'],cwd=tmp,env=env).decode().strip()
        for key in CHAIN + EXAMPLES:
            f = f'{key}.lean'
            found = [d/f for d in (HERE,FORMAL) if (d/f).is_file()]
            if len(found) != 1:
                raise RuntimeError(f'Expected a unique module {key}, found {found}')
            body = found[0].read_bytes()
            text = body.decode('utf-8-sig')
            if re.search(r'\b(sorry|admit|native_decide|axiom|unsafe|implemented_by)\b',text):
                raise AssertionError(f'Review potential proof escape in {f}')
            digest.update(f.encode()+b'\0'+body+b'\0')
            (workspace/f).write_bytes(body)
            done = subprocess.run([exe,'-j1','-o',key+'.olean',f],cwd=tmp,env=env,
                                  capture_output=True,timeout=240)
            log = (done.stdout+done.stderr).decode().replace('\r','')
            if done.returncode or re.search(r'(error:|sorryAx)',log):
                raise RuntimeError(f'{f}\n{log}')
            for name, used in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",log):
                dependencies = [a.strip() for a in used.split(',') if a.strip()]
                if set(dependencies)-ALLOWED:
                    raise AssertionError(f'{name} uses {dependencies}')
                axioms[name] = dependencies
            if key in EXAMPLES:
                examples[key] = [line for line in log.splitlines() if
                    'depends on axioms:' not in line and 'does not depend on any axioms' not in line]
            print(f'Checked {key}',flush=True)
    missing = REQUIRED - axioms.keys()
    if missing:
        raise AssertionError(f'No axiom listing for {sorted(missing)}')
    report = dict(version=version,units=CHAIN+EXAMPLES,source_sha256=digest.hexdigest(),
                  checked_axioms=axioms,examples=examples)
    output.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(f'{len(CHAIN)} core modules, {len(EXAMPLES)} demo modules, '
          f'{len(axioms)} checked axiom lists. See {output.name}.')

if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--lean',default='lean')
    args = parser.parse_args()
    build(args.lean,HERE / 'live_check.json')

