"""General Min-Sum, deterministic competitive ratio 6532014/554125."""
from .fast import Fast
from .natural import Natural

__all__=('Fast','Natural','run_tables')


def run_tables(rows,*,check=True,keep=True):
    """Return a sim.model.Trace, optionally omitting its historical covers.

    Rows are complete subset price tables. check=True includes the costly
    pairwise verification of subadditivity on every input.
    """
    policy=Fast(check=check,keep=keep)
    for row in rows:
        policy.advance(row)
    return policy.trace()
