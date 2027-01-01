// A posteriori validation of a Bellman witness using only its table of
// integers. Only the candidate integers cross the boundary between translation
// units.
#ifdef NDEBUG
#error Run this certificate with assertions enabled.
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
using Z = std::int64_t;
using U = __int128_t;
constexpr Z S = 100000000, C = 277565386, D = C + 1, B = C - S, dr = 80000;
constexpr int rows = 3470, layers = 20, n = 53;
constexpr Z pay = 34300000, step = S / 200;
static std::int32_t W[rows + 1][layers + 1][n + 1];
static_assert(rows * dr >= D && (rows - 1) * dr < D);
Z fl(U a, U b) {
  assert(a >= 0 && b > 0 && a / b < (U(1) << 62));
  return Z(a / b);
}
Z ce(U a, U b) { return fl(a + b - 1, b); }
Z prod(Z a, Z b) { return fl(U(a) * b, S); }
Z mulup(Z a, Z b) { return ce(U(a) * b, S); }
Z rat(Z a, Z b) { return fl(U(a) * S, b); }
Z ratup(Z a, Z b) { return ce(U(a) * S, b); }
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
std::pair<Z, Z> drange(Z r, Z R) {
  return {fl(U(C) * digits, ex(D - r, true)),
          ce(U(D) * digits, ex(std::max<Z>(C - R, 0), false))};
}
// Knots in units of 1e-4, deliberately kept in the original decimal scale.
constexpr int N = 13;
constexpr Z slopes[N + 1] = {10000, 7000, 6000, 5000, 4000, 3000, 2500,
                             2000,  1500, 1000, 750,  500,  400,  0};
constexpr Z cut[N + 1] = {0,    528,  1152,  2048,  3274,  4914,  5994,
                          7346, 8854, 10734, 12049, 13685, 14483, 0};
Z knot(int i) {
  Z num = (i == N ? B : cut[i] * 10000) - cut[i - 1] * 10000;
  return fl(U(num) * 10000, slopes[i - 1] - slopes[i]);
}
static Z checked = 0, choices = 0, discarded = 0, active = 0, boxes = 0;
void verify_cell(int row, Z a, Z b, const std::vector<int>& steps) {
  ++boxes;
  const Z r = (row - 1) * dr, R = std::min<Z>(row * dr, D);
  auto ds = drange(r, R);
  const Z d = ds.first, du = ds.second;
  // Denominator at lower end a. Work without intermediate rounding.
  const U den = U(S) * S - U(B) * a;
  assert(den > 0);
  const auto e = [&](Z f) {
    f = std::min(f, 2 * C);
    return fl(2 * U(S + a) * f * S, 2 * den + U(a) * f);
  };
  const auto logstep = [&](Z f) {
    return fl(2 * U(S) * a * f, 2 * den + U(a) * f);
  };
  const auto reuse = [&](Z f) { return fl(U(S) * a * f, den + U(a) * f); };
  Z xx[N + 1] = {}, weight[N + 1] = {};
  Z f = S;
  for (int i = 1; i <= N; ++i) {
    xx[i] = std::min(knot(i), rat(S, b));
    assert(xx[i] >= xx[i - 1]);
    // Exact quartic h(t)=t+1.46t^2+.33t^3+.25t^4.
    Z y = prod(a, xx[i]);
    Z integ =
        50000000 + prod(y, 48666666 + prod(y, 8250000 + prod(y, 5000000)));
    f += fl(U(slopes[i - 1] - slopes[i]) * xx[i] * y * integ, 10000 * U(S) * S);
    Z x = mulup(b, xx[i]);
    Z h =
        x +
        mulup(x, mulup(x, 146000000 + mulup(x, 33000000 + mulup(x, 25000000))));
    Z bonus = std::max<Z>(0, S - ratup(du, C) - mulup(du, h));
    weight[i] =
        fl(U(bonus) * slopes[i - 1] * (xx[i] - xx[i - 1]), 10000 * U(S));
  }
  f = prod(f, d);
  Z log0 = logstep(f);
  if (log0 >= R || R - e(f) <= -pay) {
    ++discarded;
    return;
  }
  const int next = int(ce(R - log0, dr));
  assert(next >= 1 && next <= row);
  const Z credit = std::max<Z>(C - du, 0);
  Z gain[2][N + 1] = {};
  for (int i = N; i >= 0; --i) {
    gain[0][i] = R - e(f);
    gain[1][i] = gain[0][i] - d - prod(credit, reuse(f));
    f += weight[i];
  }
  Z line[2][n + 1] = {};
  for (int t = 0; t <= int(gain[1][N] > -pay); ++t) {
    for (int q = 0; q <= n; ++q) {
      Z v = gain[t][0];
      // No convex hull, all 14 endpoints are evaluated.
      for (int i = 1; i <= N; ++i)
        v = std::max(v, gain[t][i] - xx[i] * q / 200);
      line[t][q] = v;
    }
  }
  ++active;
  for (int l = 1; l <= layers; ++l) {
    const int t = steps[l - 1];  // number of rewrites, 0 or 1
    if (t && gain[1][N] <= -pay) continue;
    const auto* table = W[next][l - 1];
    const auto* goal = W[row][l];
    // Sufficient to find any previous slope, starting near the last
    // successful one. Explicitly check BOTH ends of every x interval.
    int pref = 0;
    for (int q = 0; q <= n; ++q) {
      ++checked;
      bool found = false;
      for (int p = pref, k = 0; k <= q; ++k, p = (p == q ? 0 : p + 1)) {
        ++choices;
        const Z m = table[p] + step * p + line[t][q - p];
        const Z avail = Z(goal[q] - table[p]) * S;
        assert(m >= -30 * S && m <= 30 * S && b < S);
        if (m * a <= avail && m * b <= avail) {
          found = true;
          pref = p;
          break;
        }
      }
      if (!found) {
        fprintf(stderr, "row=%d column=%d type=%d slope=%d x=[%lld,%lld]\n",
                row, l, t, q, (long long)a, (long long)b);
        std::abort();
      }
    }
  }
}
void verify_table(const void* data, std::size_t bytes) {
  assert(bytes == sizeof(W));
  std::memcpy(W, data, sizeof(W));
  std::vector<int> steps;
  // Reverse order: up to one 1, then a 0, ... up to five 1s, then a 0.
  for (int i = 1; i <= 5; i++) {
    for (int j = 1; j <= i; j++) steps.push_back(1);
    steps.push_back(0);
  }
  assert(steps.size() == layers);
  for (int i = 0; i <= rows; ++i)
    for (int l = 0; l <= layers; ++l)
      for (int q = 0; q <= n; q++) {
        const Z w = W[i][l][q];
        assert(w >= 0 && w + q * step <= pay);
        if (i) assert(w >= W[i - 1][l][q]);
        if (l) assert(w >= W[i][l - 1][q]);
      }
  std::vector<Z> xs{0};
  while (xs.back() < ratup(S, B)) {
    Z x = xs.back();
    Z h = x < 5500000    ? 20000
          : x < 9100000  ? 40000
          : x < 12800000 ? 80000
          : x < 21000000 ? 200000
                         : 400000;
    xs.push_back(std::min(x + h, ratup(S, B)));
  }
  assert(xs.back() * B >= S * S);
  for (int i = 1; i <= rows; ++i) {
    for (size_t j = 1; j < xs.size(); ++j)
      verify_cell(i, xs[j - 1], xs[j], steps);
  }
  assert(checked > 0 && boxes == active + discarded);
  printf(
      "Verified every Bellman witness inequality. x=%d cells=%lld active=%lld "
      "discarded=%lld checks=%lld slopes tried=%lld\n",
      int(xs.size() - 1), (long long)boxes, (long long)active,
      (long long)discarded, (long long)checked, (long long)choices);
}
