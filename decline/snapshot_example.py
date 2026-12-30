"""Small counterexamples to step-internal monotonicity under logical moves."""
from fractions import Fraction as F
from pathlib import Path
import sys
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from decline.pools import run_rows
from decline.responsibilities import PartialPools
from decline.audit import audit


class Inspector(PartialPools):
    def _settle(self, fresh=0):
        super()._settle(fresh)
        if not hasattr(self, 'stages'):
            self.stages = []
        view = tuple(sorted(f.mask for f in self.files.values()))
        self.stages.append((self.now, view))


def replay(xs, expected):
    rows, row = [], []
    for x in xs:
        if x is not None:
            row.append(x)
        rows.append(tuple(row))
    policy, path = run_rows(rows, policy_type=Inspector, audit=True, fast=False)
    y = audit(policy, path)
    assert policy.rising_steps > 0 and policy.saved_reads == expected
    print('input', xs)
    for u, files in policy.stages:
        print(' t =',u, 'virtual file bitsets', files)
    print('physical snapshots', path)
    print('saved final reads', policy.saved_reads)
    print('cost',policy.book.cost,'dual',sum(map(sum,y)))


if __name__ == "__main__":
    replay([F(3,4),F(3,2),F(1,2)], 0)
    replay([F(3,2),None,3,None,1], 1)
    print("PASS")
