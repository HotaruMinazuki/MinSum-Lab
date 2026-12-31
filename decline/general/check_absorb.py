"""Exact path, transition and interruption checks for ABSORB."""
import argparse
import json
from fractions import Fraction as Q
from pathlib import Path

from . import absorb
from .audit import weighted
from .check_boundary import audit as audit_scheduler


class Model:
    Boundary = absorb.Absorb
    Intervals = absorb.AbsorbIntervals
    RATE, L, A = absorb.RATE, absorb.L, absorb.A
    FLOOR, KAPPA, EPS = absorb.FLOOR, absorb.KAPPA, absorb.EPS
    coefficients = staticmethod(absorb.coefficients)


def edge_checks():
    # File 1 has span V = 1,000 on the second arrival. Probe both
    # sides of each threshold and the two exact equalities.
    stop = 1000*(absorb.M+absorb.FUND-2)
    normal = 1000*(absorb.M+1)
    eps = Q(1, 10**9)
    probes = [(stop-eps, 'cross'), (stop, 'cross'), (stop+eps, 'absorb'),
              (normal-eps, 'absorb'), (normal, 'absorb'), (normal+eps, 'gap')]
    records = []
    for length, mode in probes:
        direct, sparse = Model.Boundary(), Model.Intervals()
        rows = weighted([Model.RATE*x for x in (1001, length, 50000)])
        for j, row in enumerate(rows):
            assert direct.advance(row) == sparse.advance(
                True, lambda a, b: row[(1 << b)-(1 << a)])
            if j == 1:
                for policy in (direct, sparse):
                    pool, = policy.pools
                    assert pool.mode == mode
                    if mode == 'absorb':
                        assert pool.pending == 1000 and pool.crossing == 0
                        assert pool.bank >= pool.cap+pool.wake-2*pool.start
        for policy in (direct, sparse):
            if mode == 'absorb':
                assert policy.stats['take_absorb'] == 1
                assert policy.stats['pending_without_draw'] > 0
        records.append([str(length), mode])
    return records


def audit():
    result = audit_scheduler(Model)
    for field in ('full', 'interval'):
        assert result[field]['absorb'] and result[field]['edge_draws']
    assert result['full']['take_absorb']
    result['edge_checks'] = edge_checks()
    return result


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    parser = argparse.ArgumentParser()
    parser.add_argument("--save", action="store_true")
    path = Path(__file__).with_name("absorb.json")
    result = audit()
    if parser.parse_args().save:
        path.write_text(json.dumps(result, sort_keys=True, indent=2)+"\n",
                        encoding="utf8", newline="\n")
    else:
        assert result == json.loads(path.read_text(encoding="utf8"))
    print(result)
