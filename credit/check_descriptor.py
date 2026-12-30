"""Compare compact Lean commands to independently materialized global projections.

The Python reference knows nothing about the descriptor selection rules. It
reconstructs every logical image from the full version history and uses exact
set equality for reuse, then exact payload intersection to choose old inputs.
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

sys.dont_write_bytecode = True
import check_heap as ref


def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b


def newest(keys, mask):
    bykey = {keys[x]: x for x in bits(mask)}
    return sum(1 << x for x in bykey.values())


def decode(row):
    width, files, jobs, read, write, ledger = row.split('|')
    active = []
    for s in filter(None, files.split(',')):
        active.append(tuple(map(int, s.split(':'))))
    tasks = []
    for s in filter(None, jobs.split(',')):
        target, fresh, used = s.split(':')
        sources = tuple(sorted(int(x) for x in used.split('+') if x))
        tasks.append((int(target), int(fresh), sources))
    entries = [tuple(map(int, s.split(':'))) for s in filter(None, ledger.split(','))]
    return (int(width), sorted(active), sorted(tasks), int(read), int(write), sorted(entries))


def reference(line, counts, cases):
    assert line.startswith("L ")
    old_n = 0
    images = {}
    old_files = {}
    c = ref.Controller()
    for i, row in enumerate(line[2:].split(';')):
        pairs = [tuple(map(int, p.split(':'))) for p in row.split() if p != '.']
        keys = [x[0] for x in pairs]
        quotes = [x[1] for x in pairs]
        full = (1 << len(keys)) - 1
        batch = full ^ ((1 << old_n) - 1)
        head = newest(keys, full)
        width = c.width(len(keys) - old_n)
        virtual = c.observe(quotes, head)
        current = {}
        files = {}
        active, tasks, book = [], [], []
        read = write = 0
        charged = set()
        for H in virtual:
            if H in images:
                g = images[H]
            else:
                live_keys = {keys[x] for x in bits(H & head)}
                g = sum(1 << x for x in bits(full) if keys[x] in live_keys)
            current[H] = g
            if not g & head:
                counts['pruned'] += 1
                continue
            assert g not in files
            rows = newest(keys, g)
            assert not rows & ~H
            if g in old_files:
                p, prior, paid = old_files[g]
                assert prior == rows
                active.append((H, rows.bit_count(), p))
                counts['reuse'] += 1
                if p != H:
                    counts['changed_virtual_reuse'] += 1
                    if 'changed_virtual_reuse' not in cases:
                        cases['changed_virtual_reuse'] = line
                if rows & ~head:
                    counts['kept_stale_rows'] += 1
            else:
                active.append((H, rows.bit_count(), 0))
                used = []
                for _, (p, prior, cost) in old_files.items():
                    if prior & rows:
                        assert p not in charged
                        used.append(p)
                        charged.add(p)
                        read += cost
                    elif prior & H:
                        counts['skipped_fully_stale_inputs'] += 1
                tasks.append((H, int(bool(rows & batch)), tuple(sorted(used))))
                paid = 1 + i % 5 + sum(x + 2 for x in bits(rows))
                write += paid
                counts['writes'] += 1
                counts['old_inputs'] += len(used)
                if len(used) > 1:
                    counts['multi_file_jobs'] += 1
                    if 'multi_file_jobs' not in cases:
                        cases['multi_file_jobs'] = line
            files[g] = (H, rows, paid)
            book.append((H, paid))
        assert all(old_files[g][0] not in charged for g in files.keys() & old_files.keys())
        counts['frames'] += 1
        counts['inputs_blocks'] += read
        counts['writes_blocks'] += write
        counts['probes'] += len(files)
        yield width, sorted(active), sorted(tasks), read, write, sorted(book)
        old_files, images, old_n = files, current, len(keys)


def check(lean, n, seed, runner='DescriptorRunner'):
    exe = shutil.which(lean)
    if exe is None:
        raise FileNotFoundError(lean)
    exe = str(Path(exe).resolve())
    env = dict(os.environ, LEAN_PATH=os.pathsep.join((str(ref.HERE), str(ref.FORMAL))))
    traces = [x for x in ref.feed(n, seed) if x[0].startswith("L ")]
    counts, digest, examples = Counter(), hashlib.sha256(), {}
    for pos in range(0, len(traces), 100):
        group = traces[pos:pos+100]
        replies = ref.run(exe, group, env, runner)
        for j, ((line, _, mode), reply) in enumerate(zip(group, replies, strict=True)):
            counts[mode + '_traces'] += 1
            stream = reference(line, counts, examples)
            rsum = wsum = 0
            for step, (ideal, actual) in enumerate(zip(stream, reply.split(';'), strict=True)):
                got = decode(actual)
                if got != ideal:
                    raise AssertionError(dict(trace=pos+j, step=step, input=line,
                                              actual=got, expected=ideal))
                rsum += got[3]
                wsum += got[4]
                assert rsum <= wsum
            digest.update((reply+'\n').encode('ascii'))
        print('checked', pos+len(group), 'traces', flush=True)
    report = dict(seed=seed, random=n, counts=counts, examples=examples, sha256=digest.hexdigest())
    (ref.HERE/(runner+'_check.json')).write_text(json.dumps(report,indent=2)+'\n', encoding='utf-8')
    print(json.dumps({**report, 'examples':list(examples)}))


if __name__=='__main__':
    args = argparse.ArgumentParser()
    args.add_argument('--lean',default='lean')
    args.add_argument('--seed',type=int,default=20261231)
    args.add_argument('--random',type=int,default=220)
    args.add_argument('--runner',default='DescriptorRunner')
    opts=args.parse_args()
    check(opts.lean, opts.random, opts.seed, opts.runner)
