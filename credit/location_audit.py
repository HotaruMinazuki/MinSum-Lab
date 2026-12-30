"""Tests for the static sorted-file location exercise in LOCATION.md.
No access to other workloads. Each table consists of one virtual key
region, with exactly one distinct label in each immutable sorted file.
"""
from __future__ import annotations
from itertools import permutations,combinations,product
from fractions import Fraction as Q
from math import comb
from filtered import Input,Filtered


def check_build(layout):
    m = len(layout)
    n = len(layout[0])
    c = Filtered(key_bits=(m*n-1).bit_length(),seed=79)
    for f in range(n):
        batch = [Input(b*n+layout[b][f],1) for b in range(m)]
        files = c.step(batch)
        assert len(files)==f+1
        assert c.cost['logical_writes'] == (f+1)*m
        assert c.cost['retired_rows'] == 0
        assert c.cost['logical_read'] == (f+1)*(f+2)//2
    for run in c.physical():
        assert len(run.rows)==m and run.total==m
        for b,row in enumerate(run.rows):
            assert row.value.key == b*n + layout[b][run.seq-1]


def directory(region, samples):
    # Build one region's table using only reads of its corresponding
    # row. IDs refer to positions in the common sorted sample list.
    prior = [None]*len(samples)
    reads = 0
    for tag,f in enumerate(samples):
        while True:
            f = region[f]
            reads += 1
            if f in samples:
                assert prior[samples.index(f)] is None
                prior[samples.index(f)] = tag
                break
    assert reads <= len(region)
    return prior


def locate(region, samples, prior, label):
    f,reads = label,[]
    while f not in samples:
        reads.append(f)
        nxt = region[f]
        if nxt == label:
            return f,reads
        f = nxt
    f = samples[prior[samples.index(f)]]
    while True:
        reads.append(f)
        nxt = region[f]
        if nxt == label:
            return f,reads
        f = nxt


def check_routes(n):
    tests = 0
    for region in permutations(range(n)):
        for k in range(1,n+1):
            aggregate = [0]*n
            for samples in combinations(range(n),k):
                prior = directory(region,samples)
                for label in range(n):
                    f,reads = locate(region,samples,prior,label)
                    assert region[f] == label
                    aggregate[label] += len(reads)
                    tests += 1
            for probes in aggregate:
                assert Q(probes,comb(n,k)) <= Q(2*n,k)-1
    return tests


def check_erasure(layout,marked):
    m = len(layout)
    n = len(layout[0])
    mask = set(marked)
    samples = (0,)
    tables = [directory(row,samples) for row in layout]
    erased = set()
    for b,region in enumerate(layout):
        for label in range(n):
            f,read = locate(region,samples,tables[b],label)
            pos = b*n+f
            if pos in mask and all((b*n+g not in mask or g==f) for g in read):
                erased.add(pos)
    class Missing(Exception):
        pass
    class Partial:
        def __init__(self,b):
            self.b = b
        def __getitem__(self,f):
            if self.b*n+f in erased:
                raise Missing(f)
            return layout[self.b][f]
    for b in range(m):
        visible = {f:layout[b][f] for f in range(n) if b*n+f not in erased}
        absent = set(range(n))-set(visible.values())
        for label in absent:
            try:
                f,_ = locate(Partial(b),samples,tables[b],label)
            except Missing as found:
                f, = found.args
            assert f not in visible
            visible[f] = label
        assert tuple(visible[i] for i in range(n)) == layout[b]
    return len(erased)


def main():
    count = erasures = route = 0
    for n in (2,3):
        for layout in product(permutations(range(n)),repeat=n):
            check_build(layout)
            count += 1
            # q=n is a worst-case bound for one sampled file number.
            l = 1+(n*n-1)//(2*n)
            total = 0
            for marked in combinations(range(n*n),l):
                total += check_erasure(layout,marked)
                erasures += 1
            assert 2*total >= comb(n*n,l)*l
    for n in range(2,7):
        route += check_routes(n)
    print('actual deadline layouts',count)
    print('erasure/recovery experiments',erasures)
    print('individual sorted-file lookups',route)
    print('exact finite expectations and accounting passed')


if __name__ == '__main__':
    main()

