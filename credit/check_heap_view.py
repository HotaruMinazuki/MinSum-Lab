"""Compare direct heap-order snapshots with ordered snapshots.
Generate only a temporary adapter from HeapRunner's existing input protocol.
"""
from __future__ import annotations
import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import shutil
import sys
import tempfile

sys.dont_write_bytecode = True
import check_heap as ref


def witness():
    weights = [102,116,116,114,122]
    rows = []
    for i in range(len(weights)):
        d = 1 << (10 * (i+2) * (i+1) * (i+2)).bit_length()
        row = " ".join(f"{x}:{d*w-1}" for x,w in enumerate(weights[:i+1]))
        rows.append(row)
    return [("R "+";".join(rows),None,"R"),("L "+";".join(rows),None,"L")]


def decode(text):
    d, files = text.split('|')
    return int(d), sorted(map(int,files.split(','))) if files else []


def run(lean, n, seed):
    exe = shutil.which(lean)
    if exe is None:
        raise FileNotFoundError(lean)
    exe = str(Path(exe).resolve())
    env = dict(os.environ,LEAN_PATH=os.pathsep.join((str(ref.HERE),str(ref.FORMAL))))
    traces = witness()+list(ref.feed(n,seed))
    adapter = (ref.HERE/'HeapRunner.lean').read_text(encoding='utf-8-sig')
    assert adapter.count('import HeapPrecision')==1 and adapter.count('Ticket.Dyadic.Heaped')==1
    adapter = adapter.replace('import HeapPrecision','import HeapViewCausal')
    adapter = adapter.replace('Ticket.Dyadic.Heaped','Ticket.Dyadic.Quick')
    digest, counts, samples = hashlib.sha256(), Counter(), []
    with tempfile.TemporaryDirectory(dir=ref.HERE, prefix='view_check_') as d:
        path = Path(d)/'ViewRunner.lean'
        path.write_text(adapter, encoding='utf-8')
        runner = str(path.relative_to(ref.HERE).with_suffix(''))
        for pos in range(0,len(traces),128):
            data = traces[pos:pos+128]
            ordered = ref.run(exe,data,env,'HeapRunner')
            direct = ref.run(exe,data,env,runner)
            for off,(record,src,dst) in enumerate(zip(data,ordered,direct,strict=True)):
                row,target,kind = record
                counts[kind+'_traces'] += 1
                for i,(a,b) in enumerate(zip(src.split(';'),dst.split(';'),strict=True)):
                    if decode(a)!=decode(b):
                        raise AssertionError(dict(index=pos+off,step=i,input=row,ordered=a,view=b))
                    if target is not None:
                        if decode(b)!=target[i]:
                            raise AssertionError(dict(index=pos+off,step=i,input=row,expected=target[i],view=b))
                        counts['independent_frames']+=1
                    counts['checked_frames'] += 1
                    if a!=b:
                        counts['reordered_frames']+=1
                        if len(samples)<2:
                            samples.append(dict(mode=row[:1],step=i,ordered=a,direct=b))
                    digest.update((b+'\n').encode('ascii'))
            print(f'checked {pos+len(data)} traces',flush=True)
    if len(samples)<2:
        raise AssertionError('Witness did not exercise a nontrivial permutation')
    report = dict(seed=seed,random=n,counts=counts,samples=samples,sha256=digest.hexdigest())
    (ref.HERE/'heap_view_check.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(report))


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--lean',default='lean')
    parser.add_argument('--seed',type=int,default=20261231)
    parser.add_argument('--random',type=int,default=180)
    args=parser.parse_args()
    run(args.lean,args.random,args.seed)

