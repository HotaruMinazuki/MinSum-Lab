"""Optimal uniform-slot stable-range replay by weighted intervals and integral min-cost flow.

Costs may vary per request. Each row is (label, flush cost, extra hit cost,
eventual destage cost). A pending version's destage cost is fixed on arrival.
"""

from heapq import heappop, heappush


def intervals(events, k):
    """Return the minimum drained bill and original time indices to protect until reuse."""
    n = len(events)
    if k < 0:
        raise ValueError("negative capacity")
    base = sum(f + c for _, f, h, c in events)
    if not n:
        return 0, set()
    by_label = {}
    jobs = []
    for i, (label, f, h, c) in enumerate(events):
        if min(f, h, c) < 0:
            raise ValueError("negative price")
        if label in by_label:
            j = by_label[label]
            gain = events[j][3] - h
            if gain < 0:
                raise ValueError("negative hit savings: overflow-only flow reduction not valid")
            if gain > 0:
                jobs.append((j, i, gain))
        by_label[label] = i
    if k == 0 or not jobs:
        return base, set()
    if k >= len(by_label):
        return base - sum(g for _, _, g in jobs), {s for s, _, _ in jobs}

    # All initial arcs point forward. A residual reverse arc only gains
    # capacity after its forward arc is used. In each entry: to, cap, cost, rev.
    graph = [[] for _ in range(n)]

    def edge(u, v, capacity, price):
        fwd = [v, capacity, price, len(graph[v])]
        graph[v].append([u, 0, -price, len(graph[u])])
        graph[u].append(fwd)
        return fwd

    for i in range(n - 1):
        edge(i, i + 1, k, 0)
    jumps = {u: edge(u, v, 1, -gain) for u, v, gain in jobs}

    # Initial shortest paths are DAG distances from time zero.
    potential = [0] * n
    for u in range(n - 1):
        for v, cap, price, _ in graph[u]:
            if cap:
                potential[v] = min(potential[v], potential[u] + price)
    bill = base
    for _ in range(k):
        dist = [None] * n
        parent = [None] * n
        dist[0] = 0
        todo = [(0, 0)]
        while todo:
            old, u = heappop(todo)
            if dist[u] != old:
                continue
            for arc in graph[u]:
                v, cap, price, _ = arc
                if cap == 0:
                    continue
                reduced = price + potential[u] - potential[v]
                assert reduced >= 0
                d = old + reduced
                if dist[v] is None or d < dist[v]:
                    dist[v] = d
                    parent[v] = (u, arc)
                    heappush(todo, (d, v))
        potential = [x + y for x, y in zip(potential, dist)]
        if potential[-1] >= 0:
            break  # remaining flow can run on the time chain
        bill += potential[-1]
        v = n - 1
        while v != 0:
            u, arc = parent[v]
            arc[1] -= 1
            graph[v][arc[3]][1] += 1
            v = u
    keep = {i for i, arc in jumps.items() if arc[1] == 0}
    assert base - sum(g for u, v, g in jobs if u in keep) == bill
    return bill, keep


def offline(events, k):
    """Give a legal overflow-only file pick at each step and drain all remaining files."""
    bill, protect = intervals(events, k)
    pending = {}
    # Keep an index of the disposable ranges. Stale entries are ignored.
    disposable = []
    paid = 0
    victims = []
    for t, (label, f, h, c) in enumerate(events):
        paid += f + (h if label in pending else 0)
        pending[label] = t
        if t not in protect:
            disposable.append(t)
        pick = ()
        if len(pending) > k:
            while True:
                pos = disposable.pop()
                v = events[pos][0]
                if pending.get(v) == pos:
                    del pending[v]
                    paid += events[pos][3]
                    pick = (v,)
                    break
        victims.append(pick)
    paid += sum(events[j][3] for j in pending.values())
    assert paid == bill and len(pending) <= k
    return bill, tuple(victims) + (tuple(pending),)
