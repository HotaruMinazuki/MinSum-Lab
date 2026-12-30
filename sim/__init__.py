"""Min-Sum Dynamization research simulator. Python ≥3.11, standard library."""
from .model import (
    KV, Decay, Trace, Frame, Policy, Batch, Cover, Replay,
    frames, members, ratio, run, score, union,
)
from .algorithms import (
    POLICIES, AdaptiveBinary, Binary, GreedyDual, FullMerge, NeverMerge,
    PooledRent, MatureRent, AllMature,
)
from .exact import (
    SearchLimit, opt_cost, compact_cost, optimum, newest_optimum, cover_dp, brute,
)
from .intervals import interval_optimum
from .verify import verify_dual, verify_kv_reads, global_instance
from .dual import OnlineDual, DualStep, dual_rows, greedy_rows
from .declining import DecliningDual, declining_rows, declining_certificate
from .deadline import Deadline
from .capped import Capped, Packed, SeparateFirst
from .general import General, run_tables
from .scalar import Scalar
from .stream_lsm import SparseLSM
from .oracle12 import Suffix12
from .setopt import set_dp, rectangle_dp
