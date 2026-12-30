"""Exact certificate for the failure of the virtual suffix-only budget.

Run python sparse_obstruction.py. All work is local and integer based.
The DP only checks the standard fixed-weight model.
"""
from fractions import Fraction


def small_family(depth, branching):
    """Return an uncompressed sequence with None for an empty batch."""
    assert 1 <= depth and 2 <= branching and (depth + 1) * branching ** depth <= 500_000
    skeleton = [1]
    for h in range(1, depth + 1):
        skeleton = skeleton * branching + [None] * branching ** h
    leaves = [i + 1 for i, x in enumerate(skeleton) if x is not None]
    for i, end in zip(leaves, leaves[1:] + [len(skeleton)]):
        skeleton[i - 1] = branching + max((t & -t for t in range(i + 1, end + 1)), default=0)
    return skeleton


def virtual(seq):
    """Charge only final components built in a step. Return virtual writes and merge count."""
    stack = []
    writes = merges = 0
    for t, item in enumerate(seq, 1):
        if item is not None:
            stack.append(item)
        p, k = t & -t, len(stack)
        while k and stack[k - 1] <= p:
            k -= 1
        if len(stack) - k >= 2:
            stack[k:] = [sum(stack[k:])]
            writes += stack[-1]
            merges += 1
        elif item is not None:
            writes += item
    return writes, merges


def standard_dp(seq):
    """Last root of the stack is pivot k. Charge writes l..k and reads k..r-1."""
    begins = [i for i, w in enumerate(seq) if w is not None]
    m = len(begins)
    assert m <= 300
    prefix = [0]
    for i in begins:
        prefix.append(prefix[-1] + seq[i])
    begins.append(len(seq))
    dp = [[0] * (m + 1) for _ in range(m + 1)]
    for r in range(1, m + 1):
        for l in range(r - 1, -1, -1):
            dp[l][r] = min(dp[l][k] + dp[k + 1][r] + prefix[k + 1] - prefix[l]
                           + begins[r] - begins[k] for k in range(l, r))
    return dp[0][m]


def main():
    print("finite traces: d B leaves steps virtual_writes merge_count lower_bound exact_OPT")
    for d, b in ((1, 4), (2, 5), (3, 4), (4, 3), (6, 2), (2, 16)):
        seq = small_family(d, b)
        m = b ** d
        writes, merges = virtual(seq)
        opt = standard_dp(seq)
        lower = d * m * b
        assert len(seq) == (1 + d) * m
        assert writes == sum(w for w in seq if w is not None) and not merges
        assert opt >= lower + writes  # The certificate excludes all first writes.
        print(d, b, m, len(seq), writes, merges, lower, opt)
    print("analytic lower bounds only (no large traces): d B floor[10^6*d*m*M/(V_upper+n)]/10^6")
    for d in (2, 3, 5, 10, 20, 50, 100, 200, 500, 1000):
        b = d ** 4
        m = b ** d
        n = (1 + d) * m
        upper = m * b + n * n.bit_length()
        ratio = Fraction(d * m * b, upper + n)
        units = int(1_000_000 * ratio)
        print(d, b, f"{units // 1_000_000}.{units % 1_000_000:06d}")


if __name__ == "__main__":
    main()
