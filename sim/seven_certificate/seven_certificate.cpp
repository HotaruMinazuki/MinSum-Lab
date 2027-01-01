// K=7 certificate. Integer comparisons only, no floating-point tests.
// g++ -std=c++17 -O3 seven_certificate.cpp -o seven_certificate
#include <algorithm>
#ifdef NDEBUG
#error Run this certificate with assertions enabled.
#endif
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
using I = int64_t;
constexpr I S = 100000000, C0 = 277565386, C1 = C0 + 1, B0 = C0 - S;
constexpr I GAP2 = 34300000;
inline I down(I a, I b) {
  assert(a >= 0 && b >= 0);
  return a * b / S;
}
inline I up(I a, I b) {
  assert(a >= 0 && b >= 0);
  return (a * b + S - 1) / S;
}
inline I quo(I a, I b) {
  assert(a >= 0 && b > 0);
  return a * S / b;
}
inline I qup(I a, I b) {
  assert(a >= 0 && b > 0);
  return (a * S + b - 1) / b;
}
inline I ceilp(I a, I b) {
  assert(a >= 0 && b > 0);
  return (a + b - 1) / b;
}
inline I sq(I a) { return down(a, a); }
constexpr int K = 13;
constexpr I sl[K + 1] = {S,        70000000, 60000000, 50000000, 40000000,
                         30000000, 25000000, 20000000, 15000000, 10000000,
                         7500000,  5000000,  4000000,  0};
constexpr I it[K + 1] = {0,         5280000,   11520000,  20480000, 32740000,
                         49140000,  59940000,  73460000,  88540000, 107340000,
                         120490000, 136850000, 144830000, B0};
I ell[K + 1], ellp[K + 1];
void knots() {
  for (int h = 1; h <= K; h++) {
    ell[h] = quo(it[h] - it[h - 1], sl[h - 1] - sl[h]);
    ellp[h] = qup(it[h] - it[h - 1] + (h == K), sl[h - 1] - sl[h]);
    assert(ellp[h - 1] < ell[h] && ellp[h] < 9 * S);
  }
}
struct Box {
  I lo, hi;
};
Box exp_pos(I t) {
  // t in [0,2.776]. tail after order 23 < 1e-8
  assert(t >= 0 && t <= 278000000);
  I f = S, g = S;
  for (int i = 23; i >= 1; i--) {
    f = S + down(f, t) / i;
    g = S + ceilp(up(g, t), i);
  }
  return {f, g + 1};
}
Box d_range(I r0, I r1) {
  assert(r0 >= 0 && r0 <= r1);
  return {quo(C0, exp_pos(C1 - r0).hi),
          r1 >= C0 ? C1 : qup(C1, exp_pos(C0 - r1).lo)};
}
constexpr I RSTEP = 80000, XSTEP = 20000, dp = 500000;
constexpr int J = 53, R = (C1 + RSTEP - 1) / RSTEP, L = K;
static_assert(S % dp == 0);
constexpr int order[21] = {-1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1,
                           1,  1, 1, 0, 1, 1, 1, 1, 1, 0};
struct Line {
  int32_t v[J + 1];
};
static Line value[R + 1][21];
inline I h_up(I t) {
  // h(t)=t+1.46t^2+.33t^3+.25t^4
  return t + up(up(t, t), 146000000 + up(t, 33000000 + ceilp(t, 4)));
}
struct Xcell {
  I x, y, base, an[L + 1], slope[L + 1], prob[L + 1];
  I den_up, den_lo;
  Xcell(I lo, I hi) : x(lo), y(hi) {
    base = S;
    an[0] = 0;
    assert(x >= 0 && y > x && x < qup(S, B0));
    den_up = S - down(B0, x);
    den_lo = S - up(B0, x);
    assert(den_lo > 0);
    for (int h = 1; h <= K; h++) {
      I m = min(ell[h], quo(S, y)), w = down(x, m);
      // H(x*m)/x >= m*w*(1/2 + .486*w + .0825*w*w + .05*w^3)
      I g = 50000000 + down(w, 48600000 + down(w, 8250000 + down(w, 5000000)));
      base += down(sl[h - 1] - sl[h], down(m, down(w, g)));
      an[h] = m;
      assert(an[h] >= an[h - 1]);
      slope[h] = h_up(up(y, m));
      prob[h] = down(sl[h - 1], an[h] - an[h - 1]);
    }
  }
};
vector<Xcell> xs;
void cells() {
  I x = 0, stop = qup(S, B0);
  while (x < stop) {
    I dx = (x < 5500000
                ? XSTEP
                : (x < 9100000 ? 2 * XSTEP
                               : (x < 12800000 ? 4 * XSTEP
                                               : (x < 21000000 ? 10 * XSTEP
                                                               : 20 * XSTEP))));
    I y = min(x + dx, stop);
    xs.emplace_back(x, y);
    x = y;
  }
}
struct Move {
  I low, high;
  int k;
  I phi[2][J + 1];
  bool active[2];
};
inline I eper(I f, const Xcell& z) {
  // lower bound (1+x) log(1+x*f/(1-b*x))/x
  I g = min(f, 2 * C0);
  return quo(down(S + z.x, g), z.den_up + ceilp(up(z.x, g), 2));
}
inline I loss(I f, const Xcell& z) {
  I t = down(z.x, f);
  return quo(t, z.den_up + t);
}
inline I logstep(I f, const Xcell& z) {
  I t = down(z.x, f);
  return quo(t, z.den_up + ceilp(t, 2));
}
void phivec(const Xcell& z, const I* cost, I base, I* phi) {
  // phi[j]=base - min_k(cost[k]+dp*j*an[k]/S).
  for (int j = 0; j <= J; j++) {
    I minimum = cost[0];
    for (int k = 1; k <= L; k++)
      minimum = min(minimum, cost[k] + j * z.an[k] / (S / dp));
    phi[j] = base - minimum;
  }
}
inline bool make_move(I r1, Box d, const Xcell& z, Move& mv) {
  I f = down(d.lo, z.base), e = logstep(f, z);
  if (e >= r1) return false;
  I a = eper(f, z);
  if (r1 - a <= -GAP2) return false;
  mv.active[0] = true;
  mv.active[1] = (r1 - a - d.lo - down(C0 - min(C0, d.hi), loss(f, z)) > -GAP2);
  mv.low = z.x;
  mv.high = z.y;
  mv.k = int(ceilp(r1 - e, RSTEP));
  I cbase = S - qup(d.hi, C0), w = C0 - min(C0, d.hi);
  I cost[2][L + 1];
  for (int k = L; k >= 0; k--) {
    cost[0][k] = eper(f, z);
    if (mv.active[1]) cost[1][k] = cost[0][k] + down(w, loss(f, z));
    if (k) f += down(z.prob[k], max<I>(0, cbase - up(d.hi, z.slope[k])));
  }
  phivec(z, cost[0], r1, mv.phi[0]);
  if (mv.active[1]) phivec(z, cost[1], r1 - d.lo, mv.phi[1]);
  return true;
}
inline void step_move(int layer, const Move& mv, I* best) {
  int t = order[layer];
  const auto& old = value[mv.k][layer - 1].v;
  const auto phi = mv.phi[t];
  int m = 0;
  // Any m<=j proves an upper bound. This search only affects tightness.
  auto candidate = [&](int j, int h) -> I {
    I v = old[h], s = v + dp * h + phi[j - h];
    return v * S + s * (s > 0 ? mv.high : mv.low);
  };
  for (int j = 0; j <= J; j++) {
    I z = candidate(j, m);
    while (m < j) {
      I y = candidate(j, m + 1);
      if (y > z) break;
      ++m;
      z = y;
    }
    best[j] = max(best[j], z);
  }
}
void generate() {
  vector<Move> moves[2];
  for (int i = 1; i <= R; i++) {
    I r0 = I(i - 1) * RSTEP, r1 = min(C1, I(i) * RSTEP);
    Box d = d_range(r0, r1);
    moves[0].clear();
    moves[1].clear();
    for (auto& z : xs) {
      Move mv{};
      if (make_move(r1, d, z, mv)) {
        assert(mv.k >= 1 && mv.k <= i);
        moves[0].push_back(mv);
        if (mv.active[1]) moves[1].push_back(mv);
      }
    }
    for (int l = 1; l <= 20; l++) {
      I best[J + 1];
      for (int j = 0; j <= J; j++)
        best[j] = S * max(value[i][l - 1].v[j], value[i - 1][l].v[j]);
      for (auto& mv : moves[order[l]]) step_move(l, mv, best);
      for (int j = 0; j <= J; j++) {
        I v = ceilp(best[j], S);
        if (v + dp * j > GAP2) {
          fprintf(stderr, "support failed %d %d %d %lld\n", i, l, j,
                  (long long)v);
          exit(2);
        }
        value[i][l].v[j] = int(v);
      }
    }
  }
}
#include "left.inc"
int main() {
  knots();
  assert(d_range(0, 0).lo >= CR && down(C0, d_range(0, 0).lo) >= T0);
  assert(exp_pos(C1 - S + GAP2).hi < 3 * C0 && qup(S, B0) < 56400000);
  cells();
  generate();
  fprintf(stderr, "R %d J %d X %d final %d %d\n", R, J, int(xs.size()),
          value[R][20].v[0], value[R][20].v[J]);
  check();
#ifdef RECHECK
  static_assert(sizeof(Line) == sizeof(int32_t) * (J + 1));
  extern void verify_table(const void*, std::size_t);
  verify_table(value, sizeof(value));
  extern void verify_left(const void*, std::size_t);
  verify_left(value, sizeof(value));
#endif
}
