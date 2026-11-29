/*
 * certify_faces.c: prove min per(A) >= 2^(1-n) on every face in faces.txt.
 *
 *   cc -O2 -o certify_faces certify_faces.c && ./certify_faces faces.txt [P Q]
 *
 * With P Q (default 1 1) it proves per(A) >= (P/Q) 2^(1-n), i.e. rho >= P/Q.
 *
 * faces.txt is written by prepare_faces.py. For one face of order n with d free
 * entries x_1..x_d in [0,1], every entry is an affine form
 *     D*a_e = c_e0 + sum_k c_ek x_k        (integers; here D = 1 for every class)
 * and the face is {x in [0,1]^d : every a_e in [0,1]}.
 *
 * Method (independent of the program that produced the dataset):
 *   - boxes are products of intervals [lo_k, hi_k] / 2^30 with integer endpoints;
 *   - each box is first shrunk by interval propagation of the constraints
 *     0 <= a_e <= 1 (exact 64-bit integer arithmetic; it only removes points
 *     outside the face). A box that becomes empty contains no point of the face;
 *   - on a nonempty box every entry a_e is at least L_e = max(0, lower end), and
 *     since all entries are nonnegative, per(A) >= sum over perfect matchings M
 *     of prod_{e in M} L_e =: B. A box is certified when B >= 2^(1-n);
 *   - otherwise the box is cut in half along its widest coordinate.
 *
 * Rounding. B is computed in IEEE double with round-to-nearest. Every L_e is
 * exact (an integer below 2^31 times 2^-30), all terms are nonnegative, and no
 * intermediate value is subnormal (each nonzero product is at least 2^-390).
 * By the standard bounds for products and sums of nonnegative floating-point
 * numbers, the computed value is at most (1 + g) times the exact B, with
 * g = k u / (1 - k u), k = n + (number of matchings), u = 2^-53. We certify only
 * when computed_B >= 2^(1-n) * (1 + 1e-9), and k u < 1e-12 for every face here,
 * so certification implies the exact B >= 2^(1-n).
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>

#define MAXD 16
#define MAXE 64
#define MAXN 16
#define GRID (1LL << 30)

typedef struct { int64_t lo[MAXD], hi[MAXD]; } Box;

static int n, m, d, D, nm;
static int64_t form[MAXE][MAXD + 1];
static int *match;            /* nm * n edge indices */

/* exact range of D*a_e*GRID over the box */
static void entry_range(const Box *b, int e, int64_t *mn, int64_t *mx) {
  int64_t a = form[e][0] * GRID, c = a;
  for (int k = 0; k < d; k++) {
    int64_t f = form[e][k + 1];
    if (f >= 0) { a += f * b->lo[k]; c += f * b->hi[k]; }
    else        { a += f * b->hi[k]; c += f * b->lo[k]; }
  }
  *mn = a; *mx = c;
}

static int64_t fdiv(int64_t a, int64_t b) { /* floor(a/b), b > 0 */
  return a >= 0 ? a / b : -((-a + b - 1) / b);
}
static int64_t cdiv(int64_t a, int64_t b) { return -fdiv(-a, b); }

/* Shrink the box using 0 <= D*a_e <= D for every edge. Returns 0 if empty. */
static int propagate(Box *b) {
  for (int round = 0; round < 64; round++) {
    int changed = 0;
    for (int e = 0; e < m; e++) {
      int64_t mn, mx;
      entry_range(b, e, &mn, &mx);
      if (mx < 0 || mn > (int64_t)D * GRID) return 0;
      for (int k = 0; k < d; k++) {
        int64_t f = form[e][k + 1];
        if (f == 0) continue;
        /* contribution of coordinate k to mn and mx */
        int64_t kmn = f >= 0 ? f * b->lo[k] : f * b->hi[k];
        int64_t kmx = f >= 0 ? f * b->hi[k] : f * b->lo[k];
        int64_t rest_mx = mx - kmx, rest_mn = mn - kmn;
        /* need rest + f*x >= 0 for some rest <= rest_mx:  f*x >= -rest_mx
           and rest + f*x <= D*GRID for some rest >= rest_mn: f*x <= D*GRID - rest_mn */
        int64_t lo_t = -rest_mx, hi_t = (int64_t)D * GRID - rest_mn;
        /* The box coordinates are real; round outward so that no real point of the
           face is removed (for |f| = 1 the quotients are integers anyway). */
        int64_t nlo, nhi;
        if (f > 0) { nlo = fdiv(lo_t, f); nhi = cdiv(hi_t, f); }
        else       { /* f < 0: x >= hi_t/f and x <= lo_t/f */
                     nlo = fdiv(-hi_t, -f); nhi = cdiv(-lo_t, -f); }
        if (nlo > b->lo[k]) { b->lo[k] = nlo; changed = 1; }
        if (nhi < b->hi[k]) { b->hi[k] = nhi; changed = 1; }
        if (b->lo[k] > b->hi[k]) return 0;
        entry_range(b, e, &mn, &mx);
      }
    }
    if (!changed) break;
  }
  return 1;
}

static double lower_bound(const Box *b) {
  double L[MAXE];
  for (int e = 0; e < m; e++) {
    int64_t mn, mx;
    entry_range(b, e, &mn, &mx);
    /* D = 1 here, so a_e >= mn / GRID exactly */
    L[e] = mn > 0 ? ldexp((double)mn, -30) : 0.0;
  }
  double s = 0.0;
  for (int t = 0; t < nm; t++) {
    double p = 1.0;
    const int *M = match + (size_t)t * n;
    for (int r = 0; r < n && p > 0.0; r++) p *= L[M[r]];
    s += p;
  }
  return s;
}

int main(int argc, char **argv) {
  if (argc != 2 && argc != 4) { fprintf(stderr, "usage: %s faces.txt [P Q]\n", argv[0]); return 2; }
  /* target ratio P/Q; the relative margin 1e-9 covers the rounding of P/Q to double */
  const double ratio = argc == 4 ? (double)atol(argv[2]) / (double)atol(argv[3]) : 1.0;
  if (!(ratio > 0)) { fprintf(stderr, "bad ratio\n"); return 2; }
  FILE *in = fopen(argv[1], "r");
  if (!in) { perror(argv[1]); return 2; }
  int classes;
  if (fscanf(in, "%d", &classes) != 1) return 2;
  uint64_t tot_cert = 0, tot_rej = 0, tot_split = 0;
  int failures = 0;
  double worst = 1e300; int worst_class = -1;
  size_t cap = 1 << 20;
  Box *stack = malloc(cap * sizeof(Box));
  if (!stack) { perror("malloc"); return 2; }
  clock_t t0 = clock();
  for (int c = 0; c < classes; c++) {
    int idx;
    if (fscanf(in, "%d %d %d %d %d %d", &idx, &n, &m, &d, &D, &nm) != 6) return 2;
    /* D = 1 makes every lower end exact; n + nm < 4000 keeps k*u below 1e-12. */
    if (D != 1 || d > MAXD || m > MAXE || n > MAXN || n + nm >= 4000) {
      fprintf(stderr, "class %d: unsupported\n", idx); return 2;
    }
    for (int e = 0; e < m; e++)
      for (int k = 0; k <= d; k++) {
        if (fscanf(in, "%lld", (long long *)&form[e][k]) != 1) return 2;
        /* small coefficients keep every 64-bit intermediate far from overflow */
        if (form[e][k] > 64 || form[e][k] < -64) { fprintf(stderr, "class %d: coefficient too large\n", idx); return 2; }
      }
    match = malloc((size_t)nm * n * sizeof(int));
    if (!match) { perror("malloc"); return 2; }
    for (int t = 0; t < nm * n; t++) if (fscanf(in, "%d", &match[t]) != 1) return 2;
    const double target = ratio * ldexp(1.0, 1 - n) * (1.0 + 1e-9);
    uint64_t cert = 0, rej = 0, split = 0;
    double class_min = 1e300;
    size_t top = 0;
    for (int k = 0; k < d; k++) { stack[0].lo[k] = 0; stack[0].hi[k] = GRID; }
    top = 1;
    int ok = 1;
    while (top) {
      Box b = stack[--top];
      if (!propagate(&b)) { rej++; continue; }
      double B = lower_bound(&b);
      if (B >= target) { cert++; if (B < class_min) class_min = B; continue; }
      int kw = 0; int64_t w = -1;
      for (int k = 0; k < d; k++) if (b.hi[k] - b.lo[k] > w) { w = b.hi[k] - b.lo[k]; kw = k; }
      if (w < 2) { ok = 0; break; }
      split++;
      if (top + 2 > cap) {
        cap *= 2;
        stack = realloc(stack, cap * sizeof(Box));
        if (!stack) { perror("realloc"); return 2; }
      }
      int64_t mid = b.lo[kw] + w / 2;
      Box l = b, r = b;
      l.hi[kw] = mid; r.lo[kw] = mid;
      stack[top++] = l; stack[top++] = r;
    }
    if (cert == 0) ok = 0; /* an empty face would be an error in the input */
    double rho = class_min * ldexp(1.0, n - 1);  /* smallest certified lower bound, as rho */
    printf("%d %s n=%d d=%d matchings=%d certified=%llu empty=%llu split=%llu min_box_rho=%.6f\n",
           idx, ok ? "OK" : "FAIL", n, d, nm, (unsigned long long)cert, (unsigned long long)rej,
           (unsigned long long)split, rho);
    fflush(stdout);
    if (!ok) failures++;
    if (rho < worst) { worst = rho; worst_class = idx; }
    tot_cert += cert; tot_rej += rej; tot_split += split;
    free(match);
  }
  printf("TOTAL classes=%d failures=%d certified=%llu empty=%llu split=%llu smallest_certified_rho=%.6f (class %d) cpu=%.0fs\n",
         classes, failures, (unsigned long long)tot_cert, (unsigned long long)tot_rej,
         (unsigned long long)tot_split, worst, worst_class, (double)(clock() - t0) / CLOCKS_PER_SEC);
  return failures ? 1 : 0;
}
