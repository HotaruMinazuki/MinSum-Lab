"""Differential and accounting checks for per-file deletable filters.
Only this auditor records a global key directory and virtual record masks.
"""
from __future__ import annotations
import sys
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from random import Random

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from sim.deadline import Deadline
from filtered import Filtered, Input

class AllCollision:
    def getrandbits(self,width):
        return 0


def outer(node):
    if node is not None:
        yield node.f
        yield from outer(node.left)
        yield from outer(node.right)


def maskiter(x):
    while x:
        bit = x & -x
        yield bit.bit_length()-1
        x -= bit


def audit(trace, seed, eps=Q(1,2), bits=12, factory=Filtered,
          remember=False, collide=False):
    c = factory(seed=seed,epsilon=eps,key_bits=bits,remember=remember)
    if collide:
        c.rng = AllCollision()
        if c.router is not None:
            c.router.rng = c.rng
    ref = Deadline(skip=False)
    latest, history, allrows = {}, {}, []
    fee = queries = probes = 0
    endpoints = []
    for t,batch in enumerate(trace):
        first = len(allrows)
        current = {v.key for v in batch}
        probes += len(current & latest.keys())
        queries += len(current)*sum(1 for r in c.physical())
        for v in batch:
            k = v.key
            i = len(allrows)
            history[i] = (history[latest[k]] if k in latest else 0) | (1<<i)
            latest[k] = i
            allrows.append(v)
        live = sum(1<<i for i in latest.values())
        arrived = ((1<<len(batch))-1)<<first
        def weight(mask):
            return sum((allrows[i].price(t) for i in maskiter(mask & live)),Q())
        ref.advance(t+1,arrived,weight)
        snapshots = c.step(batch)
        endpoints.append(tuple(sorted(tuple(r.seq for r in f) for f in snapshots)))
        kcost = c.cost
        files = list(c.physical())
        assert kcost['live'] == ref.stats.live_mass
        assert kcost['events'] == ref.stats.rounds
        assert kcost['exact_invalidations'] == probes
        if c.router is None:
            assert kcost['ram_filter_queries'] == queries
        else:
            assert kcost['ram_filter_queries'] == kcost['input_winners']
        assert kcost['point_probes'] == probes+kcost['false_probes']
        assert kcost['ram_candidates'] == kcost['point_probes']+kcost['memo_skips']
        if c.remember:
            assert kcost['false_probes'] <= kcost['index_rows']
            assert kcost['memo_live']+kcost['memo_freed'] == kcost['false_probes']
            assert kcost['memo_live'] == sum(len(r.memo) for r in files)
            assert kcost['peak_memo'] <= len(latest)
            for run in files:
                for i,key in run.memo.items():
                    assert run.alive[i] and run.rows[i].value.key == key
        assert kcost['logical_writes'] <= 4*kcost['issued']-2*kcost['live']
        assert kcost['retired_bytes']+sum(f.bytes_at_birth for f in files) == kcost['logical_writes']
        assert kcost['retired_rows']+sum(len(f.rows) for f in files) == kcost['index_rows']
        assert kcost['retired_runs']+len(files) == kcost['built_runs']
        assert kcost['built_runs'] + len(files) <= 2*kcost['batches']
        assert kcost['expiration_updates'] <= kcost['expiration_pops'] <= kcost['expiry_entries'] <= kcost['index_rows']
        assert len(files) == len({f.seq for f in files})
        assert len(files) <= len(ref.files)
        assert len(c.groups) == len(ref.pools)
        assert bool(ref.zero) == (c.archive is not None)
        seen = covered = 0
        def compare(f,mask):
            nonlocal seen,covered
            assert mask in ref.files and not seen & mask
            seen |= mask
            assert f.first == (mask & -mask).bit_length()-1
            assert f.live == weight(mask)
            if not f.run:
                assert not (mask & live)
                return
            r = f.run
            if c.router is None:
                assert r.b >= 1 and len(r.rows)*r.seq*(r.seq+1) <= eps*(1<<r.b)
            active,balances,postings = 0,[0,0],{}
            for i,(row,tag) in enumerate(zip(r.rows,r.origin)):
                value,seq = row.value,row.seq
                assert value == allrows[seq] and (1<<seq)&mask
                covered |= history[seq]
                assert bool(r.alive[i]) == (seq == latest[value.key])
                if r.alive[i]:
                    active |= 1<<seq
                    balances[tag] += value.price(t)
                    code = 0
                    for a in r.masks:
                        code = 2*code + (bin(a & value.key).count('1') % 2)
                    postings.setdefault(code,set()).add(i)
            if c.router is None:
                assert postings == r.postings
            assert balances == r.balances
            assert active == (mask & live)
        if ref.zero:
            compare(c.archive,ref.zero)
        for p,r in zip(c.groups,ref.pools):
            assert p.end == r.end and p.g == r.base_mass
            assert p.main.mass == r.main().nominal
            assert p.released == weight(r.prefix)
            compare(p.main,r.main().mask)
            rr = sorted(outer(r.outer),key=lambda f:f.priority())
            assert len(p.outer) == len(rr)
            for f,g in zip(p.outer,rr):
                assert f.end == g.end and f.mass == g.nominal
                compare(f,g.mask)
        assert seen == covered == (1<<len(allrows))-1
        assert sum(f.total for f in files) == weight(live)
        if c.router is not None:
            check_routing(c,latest,files)
    return endpoints,c.cost


def check_routing(c,latest,files):
    k,router,rows = c.cost,c.router,len(latest)
    assert k['route_installs'] == k['index_rows']
    assert k['route_installs']-k['route_uninstalls'] == router.count == rows
    if not rows:
        assert not router.capacity and not router.heads
        return
    assert rows <= router.capacity < 2*rows
    assert router.capacity <= c.epsilon*len(router.heads) < 2*router.capacity
    assert k['rehash_probes'] < 2*rows
    assert k['bucket_allocations']*c.epsilon < 8*rows
    assert k['bucket_rows_scanned'] + len(router.heads) == k['bucket_allocations']
    assert k['hash_rows'] <= len(router.masks)*(k['input_winners']+
                                             k['index_rows']+k['rehash_probes'])
    assert k['hash_rows'] + k['digit_lookups'] <= router.nibbles*(
        k['input_winners'] + k['index_rows'] + k['rehash_probes'])
    seen = {}
    for pos,node in enumerate(router.heads):
        prev = None
        while node is not None:
            r,i = node.run,node.offset
            assert r in files and r.alive[i] and r.nodes[i] is node
            key = r.rows[i].value.key
            assert key not in seen and node.prev is prev
            seen[key] = r.rows[i].seq
            cut = 0
            for mask in router.masks:
                cut = cut*2+(bin(key&mask).count('1')%2)
            assert node.bucket == cut == pos
            prev,node = node,node.next
    if hasattr(router,'trie'):
        from promoted import Branch
        def visit(node,upper,care,value):
            if isinstance(node,Branch):
                assert 0 <= node.bit < upper and len(node.child) == 2
                mask = 1<<node.bit
                visit(node.child[0],node.bit,care|mask,value)
                visit(node.child[1],node.bit,care|mask,value|mask)
                return
            key,entry = node.key,node.entry
            assert key & care == value and key not in seen
            assert entry.bucket == -1 and entry.prev is entry.next is None
            r,i = entry.run,entry.offset
            assert r in files and r.alive[i] and r.nodes[i] is entry
            assert r.memo[i] == key
            seen[key] = r.rows[i].seq
        if router.trie.root is not None:
            visit(router.trie.root,c.key_bits,0,0)
        assert k['trie_adds'] == k['false_probes']
        assert k['trie_removes'] == k['memo_freed']
        assert k['memo_skips'] == 0
        assert k['trie_branches'] <= c.key_bits*(
            k['trie_queries']+2*k['trie_adds']+k['trie_removes'])
    assert seen == latest
    for r in files:
        assert not r.postings and not r.masks
        for i,v in enumerate(r.alive):
            assert bool(v) == (r.nodes[i] is not None)


def fixtures():
    yield [[],[],[]]
    yield [[Input(1,1)],[Input(1,0)],[],[],[Input(1,3,5,0)],[],[]]
    yield [[Input(0,5),Input(0,2),Input(1,0)],[Input(1,0)],[],[Input(0,4,7,2)]]+[[]]*15
    yield [[Input(i%3,0)] for i in range(20)]
    yield [[Input(i,Q(1,4),i+2,0)] for i in range(20)]
    yield [[Input(i,32-i)] for i in range(32)]+[[]]*50
    yield [[Input(0,9)]]+[[]]*2+[[Input(0,4)]]+[[]]*2+[[Input(3,9)],[Input(4,8)],[Input(5,4)],[],[Input(6,25)]]+[[]]*26
    for steps in product(range(4),repeat=4):
        yield [[] if i==0 else [Input(i%2,(0,0,3,5)[i])] for i in steps]


def random_trace(rng):
    n = rng.randint(1,25)
    keys = rng.choice((1,2,3,7,12,100,1024))
    out = []
    for t in range(n):
        batch = []
        for _ in range(rng.choice((0,0,0,1,1,1,1,2,2,4,8))):
            size = Q(rng.choice((0,0,1,2,3,5,8,13,21,34)),rng.choice((1,1,2,4)))
            expiry = rng.choice((None,None,t,t+1,t+rng.randrange(1,10)))
            batch.append(Input(rng.randrange(keys),size,expiry,size*rng.randrange(3)/2))
        out.append(batch)
    return out


def family(m,factory=Filtered):
    c = factory(seed=7,key_bits=32)
    for i in range(m):
        c.step([Input(i*m+j,1) for j in range(m)])
    k = c.cost
    expect = m*m if c.router is not None else m*m*(m-1)//2
    assert k['ram_filter_queries'] == expect
    assert k['logical_writes'] == m*m and k['logical_read'] == m*(m+1)//2
    print('cpu-family',m,'filter lookups',k['ram_filter_queries'],'feasible cost',k['logical_writes']+k['logical_read'])


def all_collision(factory):
    n=64
    trace=[[Input(i,n)] for i in range(n)]
    if factory.__name__ == 'Promoted':
        a,memo=audit(trace,0,factory=factory,remember=True,collide=True)
        assert memo['ram_candidates'] == memo['false_probes'] == n-1
        print('all-collision 64 keys, candidates',memo['ram_candidates'],
              'peak memo',memo['peak_memo'])
        return
    a,base=audit(trace,0,factory=factory,collide=True)
    b,memo=audit(trace,0,factory=factory,remember=True,collide=True)
    assert a==b
    assert base['ram_candidates']==memo['ram_candidates']==n*(n-1)//2
    assert base['false_probes']==n*(n-1)//2 and memo['false_probes']==n-1
    print('all-collision 64 keys, candidates',memo['ram_candidates'],
          'false probes without/with memo',base['false_probes'],memo['false_probes'],
          'peak memo',memo['peak_memo'])


def main(n,factory=Filtered,remember=False):
    rng = Random(487)
    totals = Counter()
    traces = list(fixtures())+[random_trace(rng) for _ in range(n)]
    for i,trace in enumerate(traces):
        signature,k = audit(trace,17*i+31,factory=factory,remember=remember)
        if i%8 == 0:
            other,c = audit(trace,13*i+53,eps=Q(1,16),factory=factory,remember=remember)
            assert signature == other
            for name in ('issued','live','index_rows','logical_read','logical_writes'):
                assert k[name] == c[name]
        totals.update(k)
    print('fixed/random',len(traces)-n,n,'prefixes',sum(map(len,traces)))
    print('repeat with other seed/epsilon', (len(traces)+7)//8)
    for name in sorted(totals):
        if not name.startswith('peak'):
            print(name,totals[name])
    print('differential and accounting checks passed')
    for m in (4,16,64):
        family(m,factory)
    all_collision(factory)


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--random',type=int,default=2500)
    parser.add_argument('--routed',action='store_true')
    parser.add_argument('--remember',action='store_true')
    parser.add_argument('--promoted',action='store_true')
    args=parser.parse_args()
    if args.promoted:
        from promoted import Promoted
        main(args.random,Promoted,True)
    elif args.routed:
        from routed import Routed
        main(args.random,Routed,args.remember)
    else:
        main(args.random,Filtered,args.remember)
