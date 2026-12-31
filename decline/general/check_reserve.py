"""Run the common exact column, cost, and accelerated-path audit for RESERVE."""
import argparse
import json
from pathlib import Path

from . import reserve
from .audit import weighted
from .check_boundary import audit as audit_scheduler


class Model:
    Boundary = reserve.Reserve
    Intervals = reserve.ReserveIntervals
    RATE, L, A = reserve.RATE, reserve.L, reserve.A
    FLOOR, KAPPA, EPS = reserve.FLOOR, reserve.KAPPA, reserve.EPS
    coefficients = staticmethod(reserve.coefficients)


def audit():
    result = audit_scheduler(Model)
    assert result["full"]["pending_draws"] > 0
    assert result["full"]["edge_draws"] > 0
    # Five overlapping solo files, a lock whose takeover reserve is tight,
    # then another pool that absorbs it before its appointment.
    lengths = [1000, 998, 996, 994, 992, 10050, 50000]
    rows = weighted([reserve.RATE*m for m in lengths])
    direct, sparse = reserve.Reserve(), reserve.ReserveIntervals()
    for row in rows:
        assert direct.advance(row) == sparse.advance(
            True, lambda a, b: row[(1 << b)-(1 << a)])
    for policy in (direct, sparse):
        assert policy.stats["takeover_needs_draw"] > 0
        assert policy.stats["pending_without_draw"] > 0
    result["early_takeover"] = {"lengths": lengths, "draw": str(direct.advanced),
                                "counts": dict(direct.stats)}
    return result


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    parser = argparse.ArgumentParser()
    parser.add_argument("--save", action="store_true")
    path = Path(__file__).with_name("reserve.json")
    result = audit()
    if parser.parse_args().save:
        path.write_text(json.dumps(result, sort_keys=True, indent=2)+"\n",
                        encoding="utf8", newline="\n")
    else:
        assert result == json.loads(path.read_text(encoding="utf8"))
    print(result)
