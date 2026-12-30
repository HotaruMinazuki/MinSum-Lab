"""Cross-check the fast scheduler with the independently written column checker."""
from __future__ import annotations

import argparse
import json
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from random import Random

from credit.whole import mask_covers, random_rows, fixed_rows
from . import run, opt_cost, KV, verify_kv_reads, Decay
from .deadline import Deadline, static_stream
from .model import members, frames


def audit_rows(rows, totals, reason):
    rows = tuple(rows)
    slow = list(mask_covers(rows, left=True))
    policy = Deadline()
    plain = Deadline(skip=False)
    previous = ()
    before = 0
    total = 0
    for t, (row, expected) in enumerate(zip(rows, slow, strict=True), 1):
        def weight(mask):
            return sum(row[b.bit_length()-1] for b in members(mask))
        all_versions = (1 << len(row))-1
        batch = before ^ all_versions
        a = frozenset(policy.step(t, batch, previous, weight))
        b = frozenset(plain.step(t, batch, previous, weight))
        assert a == b == expected, (t, rows, a, b, expected)
        assert sum(f.bit_count() for f in a) == len(row)
        assert all(sum((old & f)==old for f in a)==1 for old in previous)
        assert sum(weight(f) for f in a) <= policy.stats.live_mass
        total += sum(weight(f) for f in a if f not in previous)+len(a)
        before, previous = all_versions, a
        totals["prefixes"] += 1
    if reason=="grid":
        flat = [row[-1] if len(row)>(len(rows[i-1]) if i else 0) else None
                for i,row in enumerate(rows)]
        assert static_stream(flat).cost == total
        opt = opt_cost(flat)
        assert opt <= total and total+2*policy.stats.live_mass <= 5*opt, (
            rows, policy.stats, total, opt)
        totals["exact_opt_comparisons"]+=1
    totals[reason] += 1
    totals["skipped_events"] += policy.stats.skipped
    totals["zero_residues"] += policy.stats.inherited_zero
    totals["forced_bases"] += policy.stats.inherited
    totals["max_physical_fanin"] = max(totals["max_physical_fanin"],policy.stats.max_fanin)


def audit_kv(rand, total):
    histories=[]
    for _ in range(rand.randint(4,24)):
        batch=[]
        for j in range(rand.randint(0,3)):
            k=rand.randint(1,7)
            if rand.random()<0.2:
                batch.append(KV.delete(k, rand.randint(0,2)))
            else:
                size=rand.randint(0,7)
                expiration=rand.randint(1,30) if rand.random()<.3 else None
                batch.append(KV(k, size, expiration, rand.randint(0,size), value=str(rand.random())))
        histories.append(tuple(batch))
    p=Deadline()
    x=run(histories,p)
    verify_kv_reads(histories,x.covers)
    # Projection may drop empty images, keep histories, and deduplicate old components.
    # Verify its bill against a separately scored decreasing trace.
    raw=tuple(frames(histories))
    rows=[tuple(f.sizes[i] if f.latest & (1<<i) else 0 for i in range(len(f.sizes)))
          for f in raw]
    slow=tuple(mask_covers(rows,left=True))
    build=read=0
    prev=frozenset()
    for cover,f in zip(slow,raw,strict=True):
        build+=sum(f.global_weight(m) for m in cover-prev)
        read+=len(cover)
        prev=cover
    assert x.build<=build and x.read<=read
    total["projected_KV"]+=1
    total["projected_steps"]+=len(histories)


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--depth",type=int,default=5)
    ap.add_argument("--random",type=int,default=3000)
    ap.add_argument("--kv",type=int,default=400)
    ap.add_argument("--seed",type=int,default=887677)
    ap.add_argument("--output",type=Path,default=Path("sim/logs/controller_audit.json"))
    a=ap.parse_args()
    assert __debug__
    rand=Random(a.seed)
    totals=Counter()
    for x in product((None,0,Q(1,4),1,2,6),repeat=a.depth):
        audit_rows(fixed_rows(x),totals,"grid")
    print("exhaustive",dict(totals),flush=True)
    for i in range(a.random):
        audit_rows(random_rows(rand,rand.randint(4,21),i%7!=0),totals,"random")
    for _ in range(a.kv):
        audit_kv(rand,totals)
    print("including random",dict(totals),flush=True)
    # Materializing every idle renewal here is infeasible. The expected count
    # and physical bill on a singleton have independent closed forms.
    probe={}
    for exponent in (6,80,500):
        q=10**exponent
        d=Deadline()
        z=run([Q(1,q),None,None],d)
        assert z.cost==3+Q(1,q) and d.stats.skipped+d.stats.rounds==3*q
        probe[str(exponent)]={"simulated_rounds":d.stats.rounds,"skipped":str(d.stats.skipped)}
    for i in range(30):
        # A singleton leaps across many turns, but may not skip a dormant
        # pool's takeover, a simultaneous activation, a drop or a new batch.
        w=10**(10+i)
        xs=[6,Q(1,w),None,Decay(Q(1,w),((5,0),)),None,1,Q(1,w),5,0]
        d=Deadline()
        z=run(xs,d)
        assert d.stats.rounds<150 and z.cost>=0
    report=dict(status="PROVED for the finite checks listed",counts=dict(totals),
                parameters=vars(a),tiny_singletons=probe,tiny_mixed=30)
    a.output.parent.mkdir(parents=True,exist_ok=True)
    a.output.write_text(json.dumps(report,indent=2,default=str)+"\n",encoding="utf-8")
    print("passed",a.output)


if __name__=="__main__":
    main()
