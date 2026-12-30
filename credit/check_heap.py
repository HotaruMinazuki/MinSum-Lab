"""Compare the heap controller to the list reference and independent simulator.
Run after building PrecisionRunner and HeapRunner. Generated reports stay here.
"""
from __future__ import annotations
import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import random
import shutil
import subprocess
import sys


HERE = Path(__file__).resolve().parent
BASE = HERE.parent
FORMAL = BASE / 'formal'
sys.dont_write_bytecode = True
sys.path[:0] = [str(BASE), str(FORMAL)]
from sim.dyadic import Controller, Projector, quotes
from sim.model import frames
from check_lsm import scenarios


def feed(n,seed):
    rng = random.Random(seed)
    for kind,trace in enumerate(scenarios(n,seed)):
        for mode in ('R','L'):
            c, phys = Controller(), Projector()
            keys, rows, expected = [], [], []
            for batch, current in zip(trace, frames(trace),strict=True):
                keys.extend(x.key for x in batch)
                d = c.width(len(batch))
                candidates = [quotes(current.sizes,d,m) for m in ('low','high','floor','ceil')]
                raw = [rng.choice(values) for values in zip(*candidates,strict=True)]
                rows.append(" ".join(f"{k}:{v}" for k,v in zip(keys,raw,strict=True)) or ".")
                virtual = c.observe(raw,current.latest if mode=='L' else None)
                actual = phys.apply(current,virtual) if mode=='L' else virtual
                expected.append((d,sorted(actual)))
            yield mode+" "+";".join(rows), expected, mode
    for ix in range(max(24, n//3)):
        keys, rows = [], []
        mode = 'L' if ix%2 else 'R'
        for step in range(8+rng.randrange(26)):
            keys.extend(rng.randrange(7) for _ in range(rng.choice((0,0,0,1,1,2,3))))
            d = 1 << (10*(len(keys)+1)*(step+1)*(step+2)).bit_length()
            raw = [rng.choice((0,1,2,3,5,d//2,d,d+1,2*d,13*d,10**24*d))
                   for _ in keys]
            rows.append(" ".join(f"{k}:{v}" for k,v in zip(keys,raw,strict=True)) or ".")
        yield mode+" "+";".join(rows), None, "arbitrary_quotes"


def run(lean,group,env,runner):
    text = '\n'.join(row[0] for row in group)+'\n'
    p = subprocess.run([lean,'-j1','--run',runner+'.lean'],input=text.encode('ascii'),
                       env=env,cwd=HERE,capture_output=True,timeout=300)
    if p.returncode:
        raise RuntimeError((p.stdout[-500:]+p.stderr[:1500]).decode(errors='replace'))
    return p.stdout.decode('ascii').splitlines()


def check(lean, n, seed):
    exe = shutil.which(lean)
    if exe is None:
        raise FileNotFoundError(lean)
    lean = str(Path(exe).resolve())
    env = dict(os.environ,LEAN_PATH=os.pathsep.join((str(HERE),str(FORMAL))))
    inputs = list(feed(n,seed))
    counts, digest = Counter(), hashlib.sha256()
    for pos in range(0,len(inputs),128):
        group = inputs[pos:pos+128]
        ref = run(lean,group,env,'PrecisionRunner')
        heap = run(lean,group,env,'HeapRunner')
        for off,(row,r,h) in enumerate(zip(group,ref,heap,strict=True)):
            source,target,kind = row
            if r != h:
                raise AssertionError(dict(index=pos+off,input=source,reference=r,heap=h))
            steps = h.split(';')
            if target is not None:
                for i,(answer,expected) in enumerate(zip(steps,target,strict=True)):
                    denom,files = answer.split('|')
                    got = (int(denom),sorted(map(int,files.split(','))) if files else [])
                    if got!=expected:
                        raise AssertionError(dict(index=pos+off,step=i,case=source,
                                                  expected=expected,heap=got))
                counts['independent_frames'] += len(steps)
            digest.update((h+'\n').encode('ascii'))
            counts[kind+'_traces'] += 1
            counts['exact_order_frames'] += len(steps)
        print(f'checked {pos+len(group)} traces', flush=True)
    report = dict(seed=seed, random=n, counts=counts,sha256=digest.hexdigest())
    (HERE/'heap_check.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(report))


if __name__=='__main__':
    args = argparse.ArgumentParser()
    args.add_argument('--lean',default='lean')
    args.add_argument('--seed',type=int,default=20261231)
    args.add_argument('--random',type=int,default=180)
    opts=args.parse_args()
    check(opts.lean,opts.random,opts.seed)

