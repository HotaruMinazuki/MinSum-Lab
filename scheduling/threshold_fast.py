"""Exact translated periods for fixed and scaled completion thresholds."""
from served_fast import FastDecaying
from threshold import Threshold
from threshold_dynamic import Scaled


class FastThreshold(FastDecaying,Threshold):
    """Use next(batch) to append a fixed-weight batch."""


class FastScaled(FastDecaying,Scaled):
    """Use next_row(row) for a complete nonincreasing-weight price row."""
