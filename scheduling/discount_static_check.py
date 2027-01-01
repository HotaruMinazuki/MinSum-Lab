"""Static-price supplement for discount_lower.md. Standard library only."""

UNIT = 100_000
A, B, C, D, E = 4411, 21221, 36502, 36150, 45091


def check_static(batches):
    # Each event is (key, weight, discount). A repeated key means a zero version.
    events = []
    boundaries = [0]
    for batch in batches:
        assert 1 <= len(batch) <= 5
        events.extend(batch)
        boundaries.append(len(events))
    n = len(events)

    def visible(mask):
        keys = {}
        for i, (key, weight, discount) in enumerate(events):
            if (mask >> i) & 1:
                keys[key] = (weight, discount)
        return {k: p for k, p in keys.items() if p[0]}

    def price(items):
        total = sum(w for key, (w, _) in items.items() if key != "X")
        reductions = sum(z for _, z in items.values())
        return total + (max(0, UNIT - reductions) if "X" in items else 0)

    table = [price(visible(s)) for s in range(1 << n)]
    for s, fee in enumerate(table):
        for cut in boundaries:
            assert fee >= table[s & ~((1 << cut) - 1)]
        for t, other in enumerate(table):
            assert table[s | t] <= fee + other
    projected = 0
    for end in boundaries:
        alive = visible((1 << end) - 1)
        markers = sum(1 << i for i, (_, w, _) in enumerate(events[:end]) if not w)
        for s in range(1 << end):
            current = {k: v for k, v in visible(s).items() if k in alive}
            assert table[s] >= price(current) == table[s | markers]
            projected += 1
    return len(table) ** 2, projected


if __name__ == "__main__":
    start = [[("X", UNIT, 0)]]
    sample = start + [
        [("a", A, A)],
        [("b", B, B)],
        [("d", D, 0), ("c", C - D, C - D)],
        [("a", 0, 0), ("b", 0, 0), ("c", 0, 0), ("f", D, 0), ("g", E - D, 0)],
    ]
    print("first four local batches, pair and projection counts:", check_static(sample))
    # A tiny independent price-law test exercises saturation for stale subsets.
    saturation = start + [
        [("a", 60000, 60000)],
        [("a", 0, 0), ("b", 60000, 60000)],
        [("b", 0, 0), ("c", 60000, 60000)],
    ]
    print("saturation example, pair and projection counts:", check_static(saturation))
