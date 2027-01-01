// Independent verification from the cut up to the first unrepeated batch.
// The only input is the candidate table of integer intercepts.
// Fixed-point units are 1e-8 for table entries and input r,
// 1e-15 for exp, and 1e-11 for left-hand bounds.
#ifdef NDEBUG
#error Run this certificate with assertions enabled.
#endif
#include <algorithm>
#include <cassert>
#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
namespace checkleft {
using Z = std::int64_t;
using U = __int128_t;
constexpr Z S = 100000000, C = 277565386, D = C + 1, dr = 80000;
constexpr int rows = 3470, layers = 20, n = 53;
static std::int32_t W[rows + 1][layers + 1][n + 1];
static_assert(rows * dr >= D && (rows - 1) * dr < C);
Z fl(U a, U b) {
  assert(a >= 0 && b > 0 && a / b < (U(1) << 62));
  return Z(a / b);
}
Z ce(U a, U b) {
  assert(a >= 0 && b > 0);
  return fl(a + b - 1, b);
}
constexpr Z digits = 1000000000000000LL;
Z ex(Z t, bool top) {
  // Sum exp(t) termwise in units 1e-15. 2.78^34 / 34! < 1e-22.
  Z term = digits, total = digits;
  assert(t >= 0 && t <= 278000000);
  for (Z i = 1; i <= 33; ++i) {
    term = top ? ce(U(term) * t, S * i) : fl(U(term) * t, S * i);
    total += term;
  }
  return total + (top ? 1 : 0);
}
// Knots in units of 1e-4, deliberately kept in the original decimal scale.
constexpr int N = 13;
constexpr Z slopes[N + 1] = {10000, 7000, 6000, 5000, 4000, 3000, 2500,
                             2000,  1500, 1000, 750,  500,  400,  0};
constexpr Z cut[N + 1] = {0,    528,  1152,  2048,  3274,  4914,  5994,
                          7346, 8854, 10734, 12049, 13685, 14483, 0};
constexpr Z Q = 100000000000LL, unit = Q / S;
constexpr Z lo = C * unit, hi = D * unit, b = lo - Q;
constexpr Z neutral = 48000000000LL, clip = 17290000000LL;
constexpr Z z0 = 24400000000LL;
constexpr Z stepv = Q / 2000;
constexpr Z lams[] = {0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 14, 16};
constexpr int nl = sizeof(lams) / sizeof(*lams);
static_assert(Q % S == 0);
Z pos(Z v) { return std::max<Z>(0, v); }
Z low(Z x, Z y) { return fl(U(x) * y, Q); }
Z high(Z x, Z y) { return ce(U(x) * y, Q); }
Z quotient(Z x, Z y) { return fl(U(x) * Q, y); }
Z ceiling(Z x, Z y) { return ce(U(x) * Q, y); }
Z floor_s(U x, U y) { return x < 0 ? -ce(-x, y) : fl(x, y); }
struct Bounds {
  Z l, h;
};
Bounds ref_d(Z r0) {
  // input in units 1e-8, output units 1e-11
  return {fl(U(lo) * digits, ex(D - r0, true)),
          ce(U(hi) * digits, ex(C - r0, false))};
}
Z knotslo[N + 1], knotshi[N + 1], weights[N + 1];
void setup() {
  for (int i = 1; i <= N; ++i) {
    Z u = (i == N ? b : cut[i] * (Q / 10000)) - cut[i - 1] * (Q / 10000);
    Z v = u + (i == N ? unit : 0);
    weights[i] = (slopes[i - 1] - slopes[i]) * (Q / 10000);
    knotslo[i] = quotient(u, weights[i]);
    knotshi[i] = ceiling(v, weights[i]);
    assert(knotslo[i] > knotshi[i - 1] && knotshi[i] < 9 * Q);
  }
}
Z lossZ(Z xi) {
  Z v = 0;
  for (int i = 1; i <= N; ++i) v += low(weights[i], pos(knotslo[i] - xi));
  return v;
}
// A from (6) or the shifted version from (13).
Z A(Z u, Z shift = 0) {
  Z sum = 0;
  for (int i = 1; i <= N; ++i) {
    Z v = pos(std::min(u, knotslo[i]) - shift);
    sum += low(weights[i], low(v, v));
  }
  return sum / 2;
}
Z quadratic(Z d) {
  assert(0 <= d && d <= lo);
  return fl(U(d) * (2 * lo - d), 2 * Q);
}
void testlocal() {
  Z margin = 10 * Q;
  for (Z x = 0; x < ceiling(Q, b); x += Q / 20000) {
    Z y = x + Q / 20000;
    Z w = quotient(b + A(quotient(Q, y)), Q - low(b, x)) + Q / 2 - ce(y, 3) -
          58 * Q / 10 - 5 * y;
    margin = std::min(margin, w);
  }
  assert(margin >= 0);
  Z margin2 = 10 * Q;
  for (Z m = 0; m <= 9 * Q; m += Q / 2000) {
    const Z d = 42 * Q / 100;
    Z u = m + Q / 2000;
    Z D0 = d + low(Q - ceiling(d, lo), lossZ(u)), cost = low(d, A(m));
    Z bonus = quotient(cost, Q + high(205 * Q / 1000, cost));
    margin2 = std::min(margin2, quadratic(D0) + bonus - 2184 * Q / 1000);
  }
  assert(margin2 >= 0 && low(b, lo) * 205 > 1000 * Q);
  printf("Local (6), (12) margins %lld %lld in 10^-11\n", (long long)margin,
         (long long)margin2);
}
// Lower bound for g_* on [0,.8] by a positive power series and a tangent.
Z lower_g(Z h) {
  Z v = std::min(h, z0);
  Z v2 = low(v, v);
  Z psi = low(v2, 966 * Q / 1000 + low(1266 * Q / 1000, v));
  Z der = low(1932 * Q / 1000, v) + low(3798 * Q / 1000, v2);
  assert(der * 10 < 7 * Q);
  Z f = psi + low(der, h - v);
  Z z = Q;
  for (int j = 1; j <= 24; ++j) {
    z = low(z, h);
    f += z / j;
  }
  return quotient(f, Q - low(clip, f));
}
Z intercept(Z lambda) {
  const Z sigma = 36 * lambda / 100;
  assert(sigma * 100 == 36 * lambda);
  const Z rate = ceiling(high(hi, lambda), neutral) - sigma;
  assert(0 <= rate && rate <= Q && lower_g(4 * Q / 5) > Q);
  const int L = 20000;
  Z integral = 0, second = 0;
  for (int j = 0; j < 4 * L / 5; ++j)
    integral += pos(rate - lower_g(j * (Q / L)));
  for (int j = 0; j < L; ++j) {
    Z h = j * (Q / L);
    Z G = h + low(3 * Q / 5, low(h, h));
    second = std::max(second, high(sigma, h + Q / L) - low(G, G) / 12);
  }
  return high(neutral,
              ce(integral, L) + second + ce(5 * U(sigma) * sigma, 3 * Q));
}
// Supremum in (14), using v,r intervals half as wide as the original.
Z gains[1200];
void prepfirst() {
  for (Z& w : gains) w = 25 * Q;  // using the minimum with 25 is safe
  for (Z r = 0; r < D; r += S / 1000) {
    Z R = std::min(D, r + S / 1000) * unit;
    Z d = ref_d(r).l;
    Z M = b + quotient(d, hi);
    Z q = quadratic(M);
    Z shift = ceiling(Q, d) - quotient(Q, hi);
    assert(shift >= 0);
    for (int i = 0; i < 1200; ++i) {
      Z x = i * stepv, y = x + stepv;
      Z v = q + quotient(pos(M - R), y);
      if (x) {
        Z w = low(d, A(quotient(Q, y), ceiling(shift, x)));
        v += quotient(w, Q + high(w, high(y, y)));
      }
      gains[i] = std::min(gains[i], v);
    }
  }
}
Z combined(Z lambda) {
  Z v = intercept(lambda), answer = v;
  for (int i = 0; i < 1200; ++i) {
    Z x = i * stepv, y = x + stepv;
    Z p = v + high(high(hi, lambda), y) -
          low(Q + lambda, low(gains[i], low(x, x)));
    if (p > 0) answer = std::max(answer, ceiling(p, Q + x));
  }
  return answer;
}
// An upper bound on ln(z) via 2*atanh((z-1)/(z+1)).
Z logceil(Z z) {
  assert(z >= Q && z <= 20 * Q);
  Z u = ceiling(z - Q, z + Q), u2 = high(u, u);
  Z total = 0, power = u;
  for (int i = 1; i < 320; i += 2) {
    total += ce(power, i);
    power = high(power, u2);
  }
  // Bound omitted tail by its initial term times a geometric factor.
  return 2 * total + ce(2 * U(power) * Q, 321 * U(Q - u2));
}
Z barrier(Z d, Z lambda) {
  // Below, relax t to [d,infinity), replace c*rho by a certified lower
  // bound, and solve this enlarged minimization by direct differentiation.
  Z CR = ref_d(0).l;
  Z p = 0, f[N + 1];
  for (int i = N + 1; i >= 0; --i) {
    Z z = i <= N ? lossZ(knotshi[i]) : 0;
    Z L = Q + lambda;
    Z m = i > N ? 2 * Q + L : Q + low(L, Q - ceiling(z, lo));
    Z tl = std::max(d, quotient(L, m)), th = std::max(d, ceiling(L, m));
    Z log = logceil(ceiling(th, CR));
    Z g = low(m, tl) + floor_s(U(L) * (z - log), Q);
    if (i > N)
      p = g;
    else
      f[i] = g;
  }
  for (int round = 0; round < 6; ++round) {
    Z q = p;
    for (int i = 0; i <= N; ++i) {
      Z w = f[i] < p ? knotslo[i] : knotshi[i];
      q = std::min(q, floor_s(U(p) * w + U(f[i]) * Q, Q + w));
    }
    p = q;
  }
  return p;
}
Z credit(Bounds d, Z r0, Z a, Z aa, Z p, Z intercept, Z lambda) {
  Z H = std::min(Q, high(d.h, aa));
  Z U0 = std::max(d.h, ceiling(Q + lambda, Q + quotient(Q + lambda, hi) - H));
  Z extra = low(pos(lo - U0), d.l) / 2;
  Z kappa = std::min(7 * Q / 4, 52 * d.l / 10);
  Z A0 = extra + low(Q + lambda, kappa), T = low(d.l, lambda);
  Z v = 2 * U(A0) * a <= 5 * U(T) * Q
            ? fl(U(A0) * a * a, 5 * U(Q) * Q)
            : pos(low(T, a) - ce(5 * U(T) * T, 4 * A0));
  return low(lambda, r0) - high(intercept, Q - a) +
         floor_s(U(p) * (p >= 0 ? a : aa), Q) + low(extra, low(a, a)) + v;
}
void check() {
  setup();
  assert(ref_d(0).l >= clip && low(lo, ref_d(0).l) >= neutral);
  assert(ceiling(Q, b) < 564 * Q / 1000);
  testlocal();
  prepfirst();
  const Z terminal = barrier(ref_d(0).l, 0);
  assert(terminal >= 0);
  Z terms[nl];
  for (int i = 0; i < nl; ++i) terms[i] = combined(lams[i] * (Q / 100));
  Z minmargin = Q, mg = Q, boxed = 0, nzero = 0;
  for (int row = 1; row <= rows; row++) {
    Z r0 = (row - 1) * dr;
    Bounds d = ref_d(r0);
    Z p[nl];
    for (int i = 0; i < nl; ++i) p[i] = barrier(d.l, lams[i] * (Q / 100));
    for (Z a = 0; a < Q;) {
      Z aa = std::min(Q, a + (a < Q / 5 ? Q / 2000 : Q / 200));
      Z lhs = Q;
      for (int i = 0; i <= n; ++i)
        lhs = std::min(lhs, W[row][layers][i] * unit + ce(i * aa, 200));
      Z rhs = -10 * Q;
      for (int i = 0; i < nl; ++i)
        rhs = std::max(rhs, credit(d, r0 * unit, a, aa, p[i], terms[i],
                                   lams[i] * (Q / 100)));
      if (rhs < lhs) {
        fprintf(stderr, "Failure row=%d a=%lld lhs=%lld rhs=%lld\n", row,
                (long long)a, (long long)lhs, (long long)rhs);
        abort();
      }
      minmargin = std::min(minmargin, rhs - lhs);
      if (r0 >= S / 2) mg = std::min(mg, rhs - lhs);
      nzero += (rhs == lhs);
      ++boxed;
      a = aa;
    }
  }
  assert(boxed == 1943200);
  printf(
      "Boundary verified. boxes=%lld min=%lld equal=%lld min(r>=0.5)=%lld "
      "b6=%lld in 10^-11 units\n",
      (long long)boxed, (long long)minmargin, (long long)nzero, (long long)mg,
      (long long)terminal);
}
}  // namespace checkleft
void verify_left(const void* data, std::size_t bytes) {
  assert(data && bytes == sizeof(checkleft::W));
  std::memcpy(checkleft::W, data, bytes);
  checkleft::check();
}
