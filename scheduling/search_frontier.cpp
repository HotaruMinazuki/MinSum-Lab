// Floating-point search only. The proof uses frontier_check.py and
// frontier.json. g++ -std=c++17 -Ofast -march=native search_frontier.cpp -o
// search_frontier
#define SLOTS 4
#define LOOK 3
#define RATIO 1.263
#define CAP
#define FINE
#include <bits/stdc++.h>
using namespace std;
#ifndef SLOTS
#define SLOTS 3
#endif
#ifndef LOOK
#define LOOK 2
#endif
#ifndef GR
#define GR 50
#endif
#ifndef NB
#define NB 70
#endif
#ifndef RATIO
#define RATIO 1.260
#endif
constexpr int K = SLOTS, L = LOOK, Q = K * (L + 1), S = Q + L, grid = GR,
              N = NB;
constexpr double C = RATIO;
using Vec = array<double, S + 1>;
using Act = array<unsigned char, Q + 1>;
struct State {
  Vec v = {}, f = {};
  int d = 0, cut = 0;
  double D = 0;
  State(Vec x, int d, int cut)
      : v(x), d(d), cut(cut), D(d * .001 * (-expm1(-1. * cut / grid))) {}
};
struct Policy {
  int ir;
  array<int, N + 1> j = {};
  array<Act, N + 1> a = {};
  Vec f = {};
  double val = -1e10;
};
vector<State> states;
vector<Policy> info;
double prob[N + 1], mass[N + 1];
double eval(const Vec& f, const Vec& v) {
  double z = 0;
  for (int i = 0; i <= S; i++) z += f[i] * v[i];
  return z;
}
int kk(int q) { return 1 + (q - 1) / (L + 1); }
int ll(int q) { return (q - 1) % (L + 1); }
double prevz(const Vec& x, int a) { return a ? x[Q + a] : 1; }
Vec update(const Vec& v, double r, double x, Act& a) {
  Vec w = {};
  w[0] = 1;
  for (int l = 1; l <= L; l++) w[Q + l] = r * prevz(v, l - 1);
  w[1] = 0;
  a[0] = 0;
  double m = 0;
  for (int q = 1; q <= Q; q++) {
    int k = kk(q), l = ll(q);
    double u = r * ((q == 1 ? 0 : v[q - 1]) - v[Q] + prevz(v, l)) - k * x;
    if (u > m)
      m = u, a[q] = q;
    else
      a[q] = a[q - 1];
    w[q] = m;
  }
  return w;
}
double slope(const Vec& f, const Act& a) {
  double z = 0;
  for (int q = 1; q <= Q; q++)
    if (a[q]) z += (f[q] + (q == Q ? C : 0)) * kk(a[q]);
  return z;
}
double lambda(double r, double Dj) {
#ifdef CAP
  return min(1 - r, Dj);
#else
  return Dj;
#endif
}
double extra(double r, double Dj) {
  return (C - 1) * lambda(r, Dj) - (2 - C) * Dj;
}
bool allowed(double r, double d, double Dj) {
#ifndef CAP
  if (Dj > 1 - r + 1e-9) return false;
#endif
  return 2 * d + lambda(r, Dj) <= 1 + 1.e-9;
}
void integrate(int i, Policy& p) {
  const auto& st = states[i];
  double r = p.ir * .001;
  auto& f = p.f;
  f = {};
  f[0] = 1 + (1 - C) / r - C * r;
  double x = 0;
  for (int b = 0; b <= N; b++) {
    int j = p.j[b];
    auto& a = p.a[b];
    double d = (b < st.cut ? st.d * .001 : 0);
    double y = 1 - d - lambda(r, states[j].D);
    double u = x + mass[b] * y;
    double P = prob[b];
    x += y / grid;
    const Vec& g = states[j].f;
    f[0] += P * (g[0] + extra(r, states[j].D));
    for (int l = 1; l <= L; l++) f[l == 1 ? 0 : Q + l - 1] += P * r * g[Q + l];
    for (int q = 1; q <= Q; q++)
      if (a[q]) {
        int m = a[q], k = kk(m), l = ll(m);
        double z = P * (g[q] + (q == Q ? C : 0));
        f[0] -= z * k * u;
        if (m > 1) f[m - 1] += r * z;
        f[Q] -= r * z;
        f[l ? Q + l : 0] += r * z;
      }
  }
}
Policy step(int i, vector<int> rs, int inner) {
  const auto& st = states[i];
  Policy best;
  array<Vec, N + 1> w;
  array<double, N + 1> gain = {};
  double DD = st.d * .001;
  for (int ir : rs) {
    double r = ir * .001;
    if (DD > 1 - r + r * st.D + 1e-10) continue;
    vector<int> opts[2];
    for (int j = 0; j < int(states.size()); j++)
      for (int a = 0; a < 2; a++)
        if (allowed(r, a ? DD : 0, states[j].D)) opts[a].push_back(j);
    if (opts[0].empty() || opts[1].empty()) continue;
    Policy p;
    p.ir = ir;
    if (info[i].ir > 0) {
      for (int b = 0; b <= N; b++) {
        int j = info[i].j[b];
        if (allowed(r, b < st.cut ? DD : 0, states[j].D)) p.j[b] = j;
      }
    }
    for (int t = 0; t <= inner; t++) {
      double x = 0, val = 1 + (1 - C) / r - C * r;
      for (int b = 0; b <= N; b++) {
        int j = p.j[b];
        double d = (b < st.cut ? DD : 0);
        double y = 1 - d - lambda(r, states[j].D);
        w[b] = update(st.v, r, x + mass[b] * y, p.a[b]);
        val += prob[b] *
               (C * w[b][Q] + eval(states[j].f, w[b]) + extra(r, states[j].D));
        x += y / grid;
      }
      if (val > best.val + 1e-13) p.val = val, best = p;
      if (t == inner) break;
      double total = 0;
      for (int b = N; b >= 0; b--) {
        double h = slope(states[p.j[b]].f, p.a[b]);
        gain[b] = total / (prob[b] * grid) + h * mass[b];
        total += h * prob[b];
      }
      bool changed = false;
      for (int b = 0; b <= N; b++) {
        double vmax = -1e10;
        int imax = -1;
        for (int j : opts[b < st.cut]) {
          const auto& s = states[j];
          double v = eval(s.f, w[b]) + extra(r, s.D) + gain[b] * lambda(r, s.D);
          if (v > vmax + 1e-13) vmax = v, imax = j;
        }
        if (p.j[b] != imax) p.j[b] = imax, changed = true;
      }
      if (!changed) break;
    }
  }
  if (best.val < -1e9) abort();
  integrate(i, best);
  assert(abs(eval(best.f, st.v) - best.val) < 1e-8);
  return best;
}
double improve(int t, int stride, int inner, bool ev = false) {
  vector<Policy> next(info);
  for (int i = 0; i < int(states.size()); i++) {
    if (ev)
      integrate(i, next[i]);
    else {
      vector<int> rs;
#ifndef FINE
      for (int ir = 500; ir <= 900; ir += stride) rs.push_back(ir);
#else
      if (t > 3) {
        int s = max(1, stride >> min(5, (t - 3) / 2));
        for (int ir = max(500, info[i].ir - 4 * s);
             ir <= min(900, info[i].ir + 4 * s); ir += s)
          rs.push_back(ir);
      } else
        for (int ir = 500; ir <= 900; ir += stride) rs.push_back(ir);
#endif
      next[i] = step(i, rs, inner);
    }
  }
  info = next;
  double g = next[0].f[0];
  for (int i = 0; i < int(states.size()); i++) {
    states[i].f = info[i].f;
    states[i].f[0] -= g;
  }
  return g;
}
vector<int> pending() {
  vector<int> todo{0};
  vector<int> seen(states.size());
  seen[0] = 1;
  for (size_t l = 0; l < todo.size(); l++) {
    for (int j : info[todo[l]].j)
      if (!seen[j]) seen[j] = 1, todo.push_back(j);
  }
  return todo;
}
void save(string file) {
  auto todo = pending();
  vector<int> ids(states.size());
  for (int i = 0; i < int(todo.size()); i++) ids[todo[i]] = i;
  ofstream out(file);
  out << "[" << K << "," << L << "," << grid << "," << N << ",[\n";
  int entries = 0;
  for (int index : todo) {
    auto& w = states[index];
    auto& p = info[index];
    if (index) out << ",\n";
    out << "[" << p.ir << "," << w.d << "," << w.cut << ",[";
    for (int q = 0; q <= S; q++)
      out << (q ? "," : "") << llround(w.f[q] * 1e10);
    out << "],[";
    for (int i = 0; i <= N;) {
      int e = i + 1;
      while (e <= N && p.j[e] == p.j[i] && p.a[e] == p.a[i]) e++;
      if (i) out << ",";
      out << "[" << e - i << "," << ids[p.j[i]];
      for (int q = 1; q <= Q; q++)
        if ((q == Q || states[p.j[i]].f[q] > 1e-12) && p.a[i][q])
          out << "," << q << "," << int(p.a[i][q]);
      out << "]";
      entries++;
      i = e;
    }
    out << "]]";
  }
  out << "\n]]\n";
  cerr << "rows " << todo.size() << " entries " << entries << "\n";
}
int main(int argc, char** argv) {
  cout << setprecision(12);
  int stride = argc > 1 ? atoi(argv[1]) : 12;
  int its = argc > 2 ? atoi(argv[2]) : 15;
  int inner = argc > 3 ? atoi(argv[3]) : 4;
  int nt = argc > 4 ? atoi(argv[4]) : 9;
  for (int b = 0; b <= N; b++)
    prob[b] = exp(-1. * b / grid) * (b == N ? 1 : -expm1(-1. / grid)),
    mass[b] = b == N ? 1 : 1 - 1. / grid / expm1(1. / grid);
  vector<Vec> basis;
  for (int h = 0; h < nt; h++) {
    Vec v = {};
    v[0] = 1;
    for (int q = 1; q <= Q; q++) v[q] = .76 * h / (nt - 1);
    for (int l = 1; l <= L; l++) v[Q + l] = pow(.74, l);
    if (!h)
      for (int l = 1; l <= L; l++) v[Q + l] = 0;
    basis.push_back(v);
  }
#ifndef LEANBASE
  for (int h = 0; h < nt; h++) {
    double a = h * 1. / (nt - 1);
    Vec v = {};
    v[0] = 1;
    for (int q = 1; q <= Q; q++)
      v[q] = kk(q) == 1 ? .17 + .19 * a : .27 + .44 * a;
    for (int l = 1; l <= L; l++) v[Q + l] = pow(.56 + .15 * a, l);
    basis.push_back(v);
  }
#endif
  vector<pair<int, int>> modes = {
      {0, 0}, {390, 10}, {390, 21}, {390, 34}, {390, 41}};
#ifdef MODES
  modes = MODES;
#endif
  for (const auto& mode : modes)
    for (auto v : basis) states.emplace_back(v, mode.first, mode.second);
  info.resize(states.size());
  for (int t = 0; t < its; t++) {
    double g = improve(t, stride, inner);
    cout << "t " << t << " | g " << g << " | est " << C + g / 1.95
         << " | reachable " << pending().size() << " | "
         << clock() / double(CLOCKS_PER_SEC) << "s" << endl;
  }
  for (int t = 0; t < 40; t++) {
    double g = improve(t, stride, inner, true);
    if (t == 39) cout << "final " << g << " | " << C + g / 1.95 << endl;
  }
  save("frontier_candidate.json");
}
