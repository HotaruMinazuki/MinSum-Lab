
// Additional finite checks, from the cut up to the first R=0.
inline I floor_div(I a, I b) {
  assert(b > 0);
  return a >= 0 ? a / b : -ceilp(-a, b);
}
inline I positive(I a) { return max<I>(0, a); }
inline I Dquadratic(I d) { return down(d, C0 - ceilp(d, 2)); }
constexpr I CR = 17290000,
            T0 = 48000000;  // c*exp(-c), c^2*exp(-c), lower bounds
inline I A_min(I m) {
  I a = 0;
  for (int k = 1; k <= K; k++) a += down(sl[k - 1] - sl[k], sq(min(ell[k], m)));
  return a / 2;
}
inline I save(I m) {
  I v = 0;
  for (int k = 1; k <= K; k++)
    v += down(sl[k - 1] - sl[k], positive(ell[k] - m));
  return v;
}
void local_checks() {
  // eta/q >= ln(1+x)+5.8*x^2+5*x^3 in nonsaturated steps.
  for (I x = 0; x < qup(S, B0); x += 10000) {
    I y = x + 10000, t = min<I>(9 * S, quo(S, y));
    I a = A_min(t);
    assert(quo(B0 + a, S - down(B0, x)) + S / 2 - ceilp(y, 3) >=
           580000000 + 5 * y);
  }
  // Lower quadratic gain >= min(5.2*d,1.75); check d=.42 by concavity.
  I d = 42000000;
  for (I m = 0; m <= 9 * S; m += 100000) {
    I z = save(m + 100000), D = d + down(S - qup(d, C0), z);
    I w = down(d, A_min(m));
    assert(Dquadratic(D) + quo(w, S + up(20500000, w)) >= 218400000);
  }
}
constexpr int FIRST = 565;
I first_gain[FIRST];  // x in [i/1000,(i+1)/1000], gain/x^2
void first_steps() {
  for (int i = 0; i < FIRST; i++) first_gain[i] = 20 * S;
  for (I r0 = 0; r0 < C1; r0 += 200000) {
    I r1 = min(C1, r0 + 200000), d = d_range(r0, r1).lo;
    I D = B0 + quo(d, C1), gap = positive(D - r1), q0 = Dquadratic(D);
    I h = qup(S - quo(d, C1), d);  // (1-d/c)/d upper
    for (int i = 0; i < FIRST; i++) {
      I x = 100000 * i, y = x + 100000;
      I gain = q0 + quo(gap, y);
      if (x && h < S) {
        I t = qup(h, x), u = min<I>(9 * S, quo(S, y));
        I a = 0;
        if (t < u) {
          for (int k = 1; k <= K; k++) {
            I w = positive(min(ell[k], u) - t);
            a += down(sl[k - 1] - sl[k], sq(w));
          }
        }
        I z = down(d, a / 2);
        gain += quo(z, S + up(z, up(y, y)));
      }
      first_gain[i] = min(first_gain[i], gain);
    }
  }
}
// g(h)=f(h)/(1-c*rho*f(h)). Lower bound on the left controls.
I g_left(I h) {
  I sum = 0, pow = h;
  for (int k = 1; k <= 10; k++) {
    sum += pow / k;
    pow = down(pow, h);
  }
  I v = min<I>(h, 24400000);
  I phi = down(sq(v), 96600000 + down(126600000, v));
  I deriv = down(193200000, v) + down(379800000, sq(v));
  assert(deriv <= 70000000);
  sum += phi + down(deriv, h - v);
  return quo(sum, S - down(CR, sum));
}
I left_intercept(I lam) {
  if (!lam) return 0;
  I sigma = down(36000000, lam), rate = qup(up(C1, lam), T0) - sigma;
  assert(rate <= S);
  I val = 0;
  for (I h = 0; h < 80000000; h += 10000) val += positive(rate - g_left(h));
  I c1 = ceilp(val, 10000);
  I c2 = 0;
  for (I u = 0; u < S; u += 10000) {
    I F = sq(u + down(60000000, sq(u))) / 12;
    c2 = max(c2, up(sigma, u + 10000) - F);
  }
  I c3 = qup(up(sigma, sigma), 60000000);
  return up(T0, c1 + c2 + c3);
}
I combined_intercept(I lam) {
  I B = left_intercept(lam), out = B;
  for (int i = 0; i < FIRST; i++) {
    I x = 100000 * i, y = x + 100000;
    I v = B + up(up(lam, C1), y) - down(S + lam, down(first_gain[i], sq(x)));
    if (v > 0) out = max(out, qup(v, S + x));
  }
  return out;
}
// upper ln(z), 1<=z<=6, with a positive atanh series.
I log_hi(I z) {
  assert(z >= S && z <= 6 * S);
  I u = qup(z - S, z + S), u2 = up(u, u), w = u, val = 0;
  for (int k = 1; k < 60; k += 2) {
    val += ceilp(w, k);
    w = up(w, u2);
  }
  return 2 * val + 2;  // omitted tail <= 2*(5/7)^61/(61*(1-25/49))
}
struct Pre {
  I lam, B, den[K + 2], v[K + 2];
  void init(I l) {
    lam = l;
    B = combined_intercept(lam);
    for (int k = 0; k <= K + 1; k++) {
      I z = k > K ? 0 : save(ellp[k]);
      I m = k > K ? 3 * S + lam : S + down(S + lam, S - qup(z, C0));
      den[k] = m;
      I log = log_hi(qup(S + lam, down(m, CR)));
      v[k] = down(S + lam, z) + floor_div((S + lam) * (S - log), S);
    }
  }
  I barrier(I d, I r0) const {
    I f[K + 2];
    for (int k = 0; k <= K + 1; k++) {
      if (down(den[k], d) < S + lam)
        f[k] = v[k];
      else {
        I z = k > K ? 0 : save(ellp[k]);
        f[k] = down(S + lam, z) + down(den[k], d) - up(S + lam, r0);
      }
    }
    I p = f[K + 1];
    for (int n = 1; n <= 6; n++) {
      I w = p;
      for (int k = 0; k <= K; k++)
        if (f[k] < p) w = min(w, p + floor_div((f[k] - p) * S, S + ell[k]));
      p = w;
    }
    return p;
  }
  I rhs(I d, I d_hi, I r0, I p, I a, I aa) const {
    // Normalized payment, lower bound over a<=actual age fraction<=aa.
    I H = up(d_hi, aa), extra = 0;
    if (H <= S) {
      I C = max(d_hi, qup(S + lam, S + down(S + lam, quo(S, C1)) - H));
      if (C < C0) extra = down(C0 - C, d) / 2;
    }
    I kappa = min<I>(175000000, down(520000000, d));
    I A = extra + down(S + lam, kappa), T = down(lam, d);
    // min_{0<=u<=a} A u^2/5 + T(a-u).
    I over;
    if (2 * A * a <= 5 * T * S)
      over = down(A, sq(a)) / 5;
    else
      over = positive(down(T, a) - qup(5 * up(T, T), 4 * A));
    I q = down(lam, r0) - up(B, S - a) + floor_div(p * (p >= 0 ? a : aa), S) +
          down(extra, sq(a)) + over;
    return q;
  }
};
constexpr I lams[] = {0,        1000000,  2000000, 3000000,  4000000,
                      6000000,  8000000,  9000000, 10000000, 11000000,
                      12000000, 14000000, 16000000};
constexpr int M = sizeof(lams) / sizeof(lams[0]);
void check() {
  local_checks();
  first_steps();
  Pre cert[M];
  for (int n = 0; n < M; n++) cert[n].init(lams[n]);
  assert(cert[0].barrier(d_range(0, 0).lo, 0) >= 0);
  int fail = 0;
  I mingap = S, worstr = 0, worsta = 0, worstl = 0, checks = 0;
  for (int i = 1; i <= R; i++) {
    I r0 = (i - 1) * I(RSTEP), d = d_range(r0, r0).lo,
      d_hi = d_range(r0, r0).hi, p[M];
    for (int n = 0; n < M; n++) p[n] = cert[n].barrier(d, r0);
    for (I a = 0; a < S;) {
      I aa = min<I>(S, a + (a < 20000000 ? 50000 : 500000));
      I f = value[i][20].v[0];
      for (int j = 1; j <= J; j++)
        f = min(f, value[i][20].v[j] + up(dp * j, aa));
      I rhs = -S, lam = 0;
      for (int n = 0; n < M; n++) {
        I v = cert[n].rhs(d, d_hi, r0, p[n], a, aa);
        if (v > rhs) rhs = v, lam = lams[n];
      }
      if (rhs < f) {
        if (fail < 3)
          fprintf(stderr, "gap failed r=%lld a=%lld f=%lld rhs=%lld\n",
                  (long long)r0, (long long)a, (long long)f, (long long)rhs);
        fail++;
      }
      if (rhs - f < mingap && r0 >= 50000000) {
        mingap = rhs - f;
        worstr = r0;
        worsta = a;
        worstl = lam;
      }
      ++checks;
      a = aa;
    }
  }
  fprintf(stderr,
          "checked %lld rectangles; failures %d; min gap (r>=0.5) %lld at "
          "r=%lld a=%lld lam=%lld\n",
          (long long)checks, fail, (long long)mingap, (long long)worstr,
          (long long)worsta, (long long)worstl);
  if (fail) exit(3);
}
