"""Fit exponential waiting policies. Floating point discovery only."""

import json
import math
from pathlib import Path
import numpy as np
import torch as t
from scipy.optimize import minimize

t.set_num_threads(1)
t.set_default_dtype(t.float64)


def vec(values):
    return t.tensor(values, dtype=t.float64)


def iv(values):
    return t.tensor(values, dtype=t.long)


def reduce(v, idx, n):
    return v.new_zeros(n).index_add_(0, idx, v)


class Fit:
    def __init__(self, data, C):
        K, L, n, M, rows = data
        Q = K * (L + 1)
        self.data = data
        h = self.h = len(rows)
        self.C = C
        self.Q = Q
        self.L = L
        self.z = Q + L + 1
        self.dim = h * self.z
        self.segs = []
        rr = []
        tt = []
        dd = []
        ts = []
        for i, (r0, d0, cut, _, segments) in enumerate(rows):
            r = r0 / 1000.0
            delta = d0 / 1000.0
            D = delta * (1 - math.exp(-cut / n))
            rr.append((r - 0.5) / (min(0.781, (1 - delta) / (1 - D)) - 0.5))
            tt.append(cut / n)
            dd.append(delta)
            pos = 0
            for length, j, *support in segments:
                end = pos + length
                while pos < end:
                    stop = cut if pos < cut < end else end
                    self.segs.append((i, j, pos < cut, stop > M, support))
                    ts.append((stop - pos) / n if stop <= M else 0.0)
                    pos = stop
        self.x = np.array(rr + tt + ts)
        self.bounds = (
            [(0, 1)] * h
            + [(0, 0.82) if dd[i] else (0, 0) for i in range(h)]
            + [(0.00001, 1.5) if v else (0, 0) for v in ts]
        )
        self.delta = vec(dd)
        self.ii = iv([a[0] for a in self.segs])
        self.jj = iv([a[1] for a in self.segs])
        self.early = vec([a[2] for a in self.segs])
        self.last = vec([a[3] for a in self.segs])
        self.before = iv([0] + [b + 1 for b, a in enumerate(self.segs) if a[3]][:-1])
        act = [
            (s, q, m)
            for s, (_, _, _, _, pairs) in enumerate(self.segs)
            for q, m in zip(pairs[::2], pairs[1::2])
        ]
        self.seg = iv([u[0] for u in act])
        self.q = iv([u[1] for u in act])
        self.m = iv([u[2] for u in act])
        self.k = (self.m - 1) // (L + 1) + 1
        self.a = (self.m - 1) % (L + 1)
        self.ids = t.arange(h) * self.z
        self.count = 0

    def sums(self, vals):
        s = t.cat((vec([0]), vals.cumsum(0)))
        return s[:-1] - s[self.before][self.ii]

    def eval(self, X, ret=False):
        C, h, z, Q, L = self.C, self.h, self.z, self.Q, self.L
        ii, jj = self.ii, self.jj
        early, last = self.early, self.last
        x = vec(X).requires_grad_()
        theta = x[h : 2 * h]
        d = self.delta
        D = d * (-t.expm1(-theta))
        r = 0.5 + x[:h] * (t.clamp((1 - d) / (1 - D), max=0.781) - 0.5)
        dt = x[2 * h :]
        scale = theta / (reduce(dt * early, ii, h) + 1e-20)
        length = dt * (early * scale[ii] + 1 - early)
        if ret:
            self.length = length.detach().numpy()
            self.r = r.detach().numpy()
            self.cut = theta.detach().numpy()
        time = self.sums(length)
        f = 1 - D[jj] - d[ii] * early
        wait = self.sums(f * length)
        u = t.exp(-time)
        v = t.exp(-time - length) * (1 - last)
        prob = u - v
        integ = prob * wait + f * (prob - v * length)
        rows = []
        cols = []
        coefs = []
        idx = []
        vals = []

        def put(ri, ci, val):
            rows.append(ri)
            cols.append(ci)
            coefs.append(val)

        def add(ri, val):
            idx.append(ri)
            vals.append(val)

        ids = self.ids
        put(ids, ids * 0, t.ones_like(r))
        add(ids, 1 + (1 - C) / r - C * r)
        st = ii * z
        end = jj * z
        put(st, end, -prob * (jj != 0))
        add(st, (2 * C - 3) * D[jj] * prob)
        for a in range(1, L + 1):
            put(st + (Q + a - 1 if a > 1 else 0), end + Q + a, -prob * r[ii])
        q, m, k, a, s = self.q, self.m, self.k, self.a, self.seg
        U = st[s]
        V = end[s] + q
        w = r[ii[s]] * prob[s]

        def addv(r0, v0):
            put(r0, V, -v0)
            add(r0, C * v0 * (q == Q))

        addv(U, -k * integ[s])
        addv(U + m - 1, w * (m > 1))
        addv(U + Q, -w)
        addv(U + (Q + a) * (a > 0), w)
        dim = self.dim
        T = t.eye(dim)
        T[0, 0] = 0
        T.reshape(-1).index_add_(0, t.cat(rows) * dim + t.cat(cols), t.cat(coefs))
        rhs = reduce(t.cat(vals), t.cat(idx), dim)
        y = t.linalg.solve(T, rhs)
        floor = y[0]
        if ret:
            self.G = y.detach().numpy().copy().reshape(h, z)
            self.G[0, 0] = 0
            self.floor = floor.item()
        obj = -floor * 1e4
        obj.backward()
        self.count += 1
        if self.count in [1, 2, 10] or self.count % 100 == 0:
            print(self.count, floor.item(), flush=True)
        return obj.item(), x.grad.numpy()

    def fit(self, iters):
        ans = minimize(
            self.eval,
            self.x,
            bounds=self.bounds,
            method="L-BFGS-B",
            jac=True,
            options=dict(maxiter=iters, maxcor=30, maxls=50, ftol=1e-13),
        )
        self.x = ans.x
        self.eval(self.x, True)
        print(ans.message, ans.nit, self.floor, flush=True)

    def save(self, name, n=10000000):
        K, L, _, _, rows = self.data
        out = []
        for i, row in enumerate(rows):
            cut = round(self.cut[i] * n)
            r = math.floor(self.r[i] * n - 1e-4)
            g = [round(z * 10**12) for z in self.G[i]]
            segs = []
            end = 0
            current = 0.0
            for index, (j, targ, early, last, support) in enumerate(self.segs):
                if i != j:
                    continue
                current += self.length[index]
                nxt = 4 * n + 1 if last else round(current * n)
                if nxt > end:
                    segs.append([nxt - end, targ, *support])
                end = nxt
            out.append([r, row[1], cut, g, segs])
        Path(name).write_text(
            json.dumps([K, L, n, 4 * n, out], separators=(",", ":")) + "\n",
            encoding="ascii",
            newline="\n",
        )


if __name__ == "__main__":
    seed = Path(__file__).with_name("frontier_seed.json")
    solver = Fit(json.loads(seed.read_text(encoding="ascii")), 1.2647)
    solver.fit(500)
    solver.save("long_frontier_candidate.json")
