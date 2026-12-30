/*
 * Zero-libm IEEE-754 binary64 outward-rounded interval certifier for the
 * 1D delta'-interaction Schrodinger operator fundamental gap:
 *   - Theorem 3: Local stability Gamma''(0) > 0 vs finite-tilt gap loss at
 *     beta = -13/20 (Dirichlet) via degree-81 outward Taylor recurrence,
 *     Cauchy tail bounds, trace-matrix inertia at E in {-64/5, -10, -13/10},
 *     and interval Dalgarno-Lewis jet propagation.
 *   - Theorem 4: Certified negative gap curvature witnesses at beta = -1/2
 *     for both Dirichlet and Neumann outer boundary conditions.
 *   - Paired --selftest control and 4 adversarial sabotage mutants.
 *
 * No <math.h>, no <fenv.h>, no libm linkage. Outward rounding uses IEEE-754
 * binary64 ULP stepping around finite round-to-nearest operations under
 * -ffp-contract=off -mno-fma -fno-builtin.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    double lo;
    double hi;
} iv_t;

static double next_dn(double x) {
    uint64_t u;
    if (x != x) return x;
    if (x == 0.0) return -0x1.0p-1022;
    memcpy(&u, &x, sizeof(u));
    if (x > 0.0) u -= 1ULL;
    else u += 1ULL;
    memcpy(&x, &u, sizeof(x));
    return x;
}

static double next_up(double x) {
    uint64_t u;
    if (x != x) return x;
    if (x == 0.0) return 0x1.0p-1022;
    memcpy(&u, &x, sizeof(u));
    if (x > 0.0) u += 1ULL;
    else u -= 1ULL;
    memcpy(&x, &u, sizeof(x));
    return x;
}

static iv_t iv_pt(double x) {
    iv_t r = { x, x };
    return r;
}

static iv_t iv_hull(double a, double b) {
    iv_t r = { a < b ? a : b, a < b ? b : a };
    return r;
}

static iv_t iv_neg(iv_t a) {
    iv_t r = { -a.hi, -a.lo };
    return r;
}

static iv_t iv_add(iv_t a, iv_t b) {
    volatile double s_lo = a.lo + b.lo;
    volatile double s_hi = a.hi + b.hi;
    iv_t r = { next_dn(s_lo), next_up(s_hi) };
    return r;
}

static iv_t iv_sub(iv_t a, iv_t b) {
    return iv_add(a, iv_neg(b));
}

static double min4(double a, double b, double c, double d) {
    double m = a < b ? a : b;
    double n = c < d ? c : d;
    return m < n ? m : n;
}

static double max4(double a, double b, double c, double d) {
    double m = a > b ? a : b;
    double n = c > d ? c : d;
    return m > n ? m : n;
}

static iv_t iv_mul(iv_t a, iv_t b) {
    volatile double p1 = a.lo * b.lo;
    volatile double p2 = a.lo * b.hi;
    volatile double p3 = a.hi * b.lo;
    volatile double p4 = a.hi * b.hi;
    iv_t r = { next_dn(min4(p1, p2, p3, p4)), next_up(max4(p1, p2, p3, p4)) };
    return r;
}

static iv_t iv_div(iv_t a, iv_t b, int *div_zero) {
    if (b.lo <= 0.0 && b.hi >= 0.0) {
        *div_zero = 1;
        iv_t bad = { -1.0e300, 1.0e300 };
        return bad;
    }
    volatile double inv_lo = 1.0 / b.hi;
    volatile double inv_hi = 1.0 / b.lo;
    iv_t inv = { next_dn(inv_lo), next_up(inv_hi) };
    return iv_mul(a, inv);
}

static iv_t iv_rat(int64_t num, int64_t den, int *div_zero) {
    return iv_div(iv_pt((double)num), iv_pt((double)den), div_zero);
}

static iv_t iv_abs_iv(iv_t a) {
    if (a.lo >= 0.0) return a;
    if (a.hi <= 0.0) return iv_neg(a);
    iv_t r = { 0.0, (-a.lo > a.hi ? -a.lo : a.hi) };
    return r;
}

static iv_t iv_widen(iv_t a, double eps) {
    iv_t e = { -eps, eps };
    return iv_add(a, e);
}

/*
 * Outward Taylor recurrence on [0, 1] from outer endpoint y = 0 to center y = 1:
 *   n(n - 1) a_n = (s - E) a_{n - 2} - s a_{n - 3}
 * with a_0 = 0, a_1 = 1 (bc == 'D') or a_0 = 1, a_1 = 0 (bc == 'N').
 * Adds explicit geometric-block Cauchy tail bounds for n >= N + 1.
 */
static int eval_outward_iv(
    iv_t E, iv_t s, char bc, int N, int tail_sign_sabotage,
    iv_t *out_A, iv_t *out_C, double *out_tail_max
) {
    iv_t a[128];
    int dz = 0;
    if (N < 10 || N >= 120) return 0;

    for (int i = 0; i <= N; ++i) a[i] = iv_pt(0.0);
    if (bc == 'D') {
        a[1] = iv_pt(1.0);
    } else {
        a[0] = iv_pt(1.0);
    }

    iv_t c1 = iv_sub(s, E);
    for (int n = 2; n <= N; ++n) {
        iv_t num = iv_mul(c1, a[n - 2]);
        if (n >= 3) {
            iv_t t3 = iv_mul(s, a[n - 3]);
            num = tail_sign_sabotage ? iv_add(num, t3) : iv_sub(num, t3);
        }
        double den_d = (double)(n * (n - 1));
        a[n] = iv_div(num, iv_pt(den_d), &dz);
    }
    if (dz) return 0;

    iv_t A = iv_pt(0.0);
    iv_t C = iv_pt(0.0);
    for (int n = 0; n <= N; ++n) {
        A = iv_add(A, a[n]);
        if (n >= 1) {
            C = iv_add(C, iv_mul(iv_pt((double)n), a[n]));
        }
    }

    /* Rigorous 3-term block tail bound for n >= N + 1 via outward iv_t arithmetic:
     * Let M = max(|a_{N-2}|, |a_{N-1}|, |a_N|) and K = |s - E| + |s|.
     * Contraction rho = K / ((N + 1) * N) must satisfy rho.hi < 0.1 (in fact < 1/80 at N=81).
     */
    double m0 = iv_abs_iv(a[N - 2]).hi;
    double m1 = iv_abs_iv(a[N - 1]).hi;
    double m2 = iv_abs_iv(a[N]).hi;
    double M = m0 > m1 ? m0 : m1;
    if (m2 > M) M = m2;
    *out_tail_max = M;

    iv_t M_iv = { 0.0, M };
    iv_t K_iv = iv_add(iv_abs_iv(c1), iv_abs_iv(s));
    iv_t denom_next = iv_mul(iv_pt((double)(N + 1)), iv_pt((double)N));
    iv_t rho_iv = iv_div(K_iv, denom_next, &dz);
    if (dz || rho_iv.hi >= 0.1) {
        return 0;
    }

    iv_t one_m_rho = iv_sub(iv_pt(1.0), rho_iv);
    iv_t r_over = iv_div(rho_iv, one_m_rho, &dz);
    iv_t r_over2 = iv_div(rho_iv, iv_mul(one_m_rho, one_m_rho), &dz);
    if (dz) return 0;

    /* Sum_{m=1}^inf 3 * M * rho^m = 3 * M * rho / (1 - rho) */
    double tail_A = iv_mul(iv_pt(3.0), iv_mul(M_iv, r_over)).hi;
    /* Sum_{m=1}^inf M * (3*(N + 3*m) * rho^m) <= 3*M * (N*rho/(1-rho) + 3*rho/(1-rho)^2) */
    iv_t sum_n_rho = iv_add(iv_mul(iv_pt((double)N), r_over), iv_mul(iv_pt(3.0), r_over2));
    double tail_C = iv_mul(iv_pt(3.0), iv_mul(M_iv, sum_n_rho)).hi;

    *out_A = iv_widen(A, tail_A);
    *out_C = iv_widen(C, tail_C);
    return 1;
}

/*
 * Interval Dalgarno-Lewis jet recurrence at s = 0 around E in [E_lo, E_hi]:
 *   k = 0 (1), 1 (s), 2 (s^2), 3 (epsilon).
 * Adds Cauchy polydisk tail bound on |s| <= 1, |eps| <= 1 for n >= N + 1
 * with every majorant step outward-rounded via iv_t.
 */
static int eval_jet_iv(
    iv_t E, iv_t beta, char bc, int N, int jet_sign_sabotage,
    iv_t *out_Epp, iv_t *out_A0, iv_t *out_C0, iv_t *out_U0
) {
    iv_t a[128][4];
    iv_t maj[128];
    int dz = 0;
    if (N < 10 || N >= 120) return 0;

    for (int n = 0; n <= N; ++n) {
        for (int k = 0; k < 4; ++k) a[n][k] = iv_pt(0.0);
        maj[n] = iv_pt(0.0);
    }
    if (bc == 'D') {
        a[1][0] = iv_pt(1.0);
        maj[1] = iv_pt(1.0);
    } else {
        a[0][0] = iv_pt(1.0);
        maj[0] = iv_pt(1.0);
    }

    /* On polydisk |s| <= 1, |eps| <= 1, |s - (E + eps)| <= |E| + 2, |s| <= 1 */
    iv_t E_bound = iv_add(iv_abs_iv(E), iv_pt(2.0));
    for (int n = 2; n <= N; ++n) {
        iv_t den_iv = iv_mul(iv_pt((double)n), iv_pt((double)(n - 1)));
        iv_t negE = iv_neg(E);

        /* k = 0 */
        a[n][0] = iv_div(iv_mul(negE, a[n - 2][0]), den_iv, &dz);

        /* k = 1: (-E a[n-2][1] + a[n-2][0] - a[n-3][0]) / (n(n-1)) */
        iv_t t1 = iv_add(iv_mul(negE, a[n - 2][1]), a[n - 2][0]);
        if (n >= 3) {
            t1 = jet_sign_sabotage ? iv_add(t1, a[n - 3][0]) : iv_sub(t1, a[n - 3][0]);
        }
        a[n][1] = iv_div(t1, den_iv, &dz);

        /* k = 2: (-E a[n-2][2] + a[n-2][1] - a[n-3][1]) / (n(n-1)) */
        iv_t t2 = iv_add(iv_mul(negE, a[n - 2][2]), a[n - 2][1]);
        if (n >= 3) {
            t2 = jet_sign_sabotage ? iv_add(t2, a[n - 3][1]) : iv_sub(t2, a[n - 3][1]);
        }
        a[n][2] = iv_div(t2, den_iv, &dz);

        /* k = 3 (eps): (-E a[n-2][3] - a[n-2][0]) / (n(n-1)) */
        iv_t t3 = iv_sub(iv_mul(negE, a[n - 2][3]), a[n - 2][0]);
        a[n][3] = iv_div(t3, den_iv, &dz);

        /* Outward-rounded majorant recurrence */
        iv_t m_prev = iv_mul(E_bound, maj[n - 2]);
        if (n >= 3) {
            m_prev = iv_add(m_prev, maj[n - 3]);
        }
        maj[n] = iv_div(m_prev, den_iv, &dz);
    }
    if (dz) return 0;

    /* Cauchy tail bound from majorant at N-2..N via outward iv_t arithmetic */
    double M = maj[N - 2].hi;
    if (maj[N - 1].hi > M) M = maj[N - 1].hi;
    if (maj[N].hi > M) M = maj[N].hi;
    iv_t M_iv = { 0.0, M };
    iv_t K_iv = iv_add(E_bound, iv_pt(1.0));
    iv_t denom_next = iv_mul(iv_pt((double)(N + 1)), iv_pt((double)N));
    iv_t rho_iv = iv_div(K_iv, denom_next, &dz);
    if (dz || rho_iv.hi >= 0.1) return 0;

    iv_t one_m_rho = iv_sub(iv_pt(1.0), rho_iv);
    iv_t r_over = iv_div(rho_iv, one_m_rho, &dz);
    iv_t r_over2 = iv_div(rho_iv, iv_mul(one_m_rho, one_m_rho), &dz);
    if (dz) return 0;

    double tail_A = iv_mul(iv_pt(3.0), iv_mul(M_iv, r_over)).hi;
    iv_t sum_n_rho = iv_add(iv_mul(iv_pt((double)N), r_over), iv_mul(iv_pt(3.0), r_over2));
    double tail_C = iv_mul(iv_pt(3.0), iv_mul(M_iv, sum_n_rho)).hi;

    iv_t A[4], C[4], U[4];
    iv_t half_beta = iv_div(beta, iv_pt(2.0), &dz);
    for (int k = 0; k < 4; ++k) {
        iv_t sA = iv_pt(0.0);
        iv_t sC = iv_pt(0.0);
        for (int n = 0; n <= N; ++n) {
            sA = iv_add(sA, a[n][k]);
            if (n >= 1) sC = iv_add(sC, iv_mul(iv_pt((double)n), a[n][k]));
        }
        A[k] = iv_widen(sA, tail_A);
        C[k] = iv_widen(sC, tail_C);
        U[k] = iv_add(A[k], iv_mul(half_beta, C[k]));
    }

    /* E'' = -2 (U2 C0 + U0 C2 - U1 C1) / (Ue C0 + U0 Ce) */
    iv_t num = iv_sub(
        iv_add(iv_mul(U[2], C[0]), iv_mul(U[0], C[2])),
        iv_mul(U[1], C[1])
    );
    num = iv_mul(iv_pt(-2.0), num);
    iv_t den = iv_add(iv_mul(U[3], C[0]), iv_mul(U[0], C[3]));
    *out_Epp = iv_div(num, den, &dz);
    *out_A0 = A[0];
    *out_C0 = C[0];
    *out_U0 = U[0];
    return !dz;
}

typedef struct {
    int tilt_t_num;
    int rec_N;
    int jet_sign_sabotage;
    int64_t odd_shift_num; /* shifted by odd_shift_num / 100 */
    const char *label;
} cert_cfg_t;

static int run_certificate(const cert_cfg_t *cfg, int quiet) {
    int dz = 0;
    iv_t beta_d = iv_rat(-13, 20, &dz);
    iv_t beta_m = iv_rat(-1, 2, &dz);
    iv_t r_d = iv_rat(-20, 13, &dz);

    /* 1. Finite-tilt outward recurrence at beta = -13/20, t = cfg->tilt_t_num, D */
    int64_t E_nums[3] = { -64, -10, -13 };
    int64_t E_dens[3] = { 5, 1, 10 };
    const char *E_names[3] = { "-64/5", "-10", "-13/10" };
    iv_t F_res[3], Ap_res[3], Am_res[3], diag1_res[3];
    double tmax_res[3];

    for (int idx = 0; idx < 3; ++idx) {
        iv_t E = iv_rat(E_nums[idx], E_dens[idx], &dz);
        iv_t sp = iv_pt((double)cfg->tilt_t_num);
        iv_t sm = iv_pt((double)(-cfg->tilt_t_num));
        iv_t Ap, Cp, Am, Cm;
        double tp = 0.0, tm = 0.0;
        if (!eval_outward_iv(E, sp, 'D', cfg->rec_N, 0, &Ap, &Cp, &tp)) {
            if (!quiet) printf("FAIL[%s]: outward_iv(+s) failed at E=%s\n", cfg->label, E_names[idx]);
            return 1;
        }
        if (!eval_outward_iv(E, sm, 'D', cfg->rec_N, 0, &Am, &Cm, &tm)) {
            if (!quiet) printf("FAIL[%s]: outward_iv(-s) failed at E=%s\n", cfg->label, E_names[idx]);
            return 1;
        }
        iv_t F = iv_add(
            iv_mul(Cp, Cm),
            iv_div(iv_add(iv_mul(Cp, Am), iv_mul(Cm, Ap)), beta_d, &dz)
        );
        iv_t diag1 = iv_add(iv_div(Cp, Ap, &dz), r_d);
        if (dz) {
            if (!quiet) printf("FAIL[%s]: division by zero in trace matrix at E=%s\n", cfg->label, E_names[idx]);
            return 1;
        }
        F_res[idx] = F;
        Ap_res[idx] = Ap;
        Am_res[idx] = Am;
        diag1_res[idx] = diag1;
        tmax_res[idx] = tp > tm ? tp : tm;
    }

    if (!(Ap_res[0].lo > 0.0 && Am_res[0].lo > 0.0 && diag1_res[0].lo > 0.0 && F_res[0].lo > 0.0)) {
        if (!quiet) printf("FAIL[%s]: trace inertia failed at E=-64/5 (F=[%a, %a])\n", cfg->label, F_res[0].lo, F_res[0].hi);
        return 1;
    }
    if (!(Ap_res[1].lo > 0.0 && Am_res[1].lo > 0.0 && diag1_res[1].lo > 0.0 && F_res[1].hi < 0.0)) {
        if (!quiet) printf("FAIL[%s]: trace inertia failed at E=-10 (F=[%a, %a])\n", cfg->label, F_res[1].lo, F_res[1].hi);
        return 1;
    }
    if (!(F_res[2].lo > 0.0)) {
        if (!quiet) printf("FAIL[%s]: F > 0 failed at E=-13/10 (F=[%a, %a])\n", cfg->label, F_res[2].lo, F_res[2].hi);
        return 1;
    }

    /* 2. Free (t = 0) odd and even enclosures at beta = -13/20, D */
    iv_t half_bd = iv_div(beta_d, iv_pt(2.0), &dz);
    iv_t shift_iv = iv_rat(cfg->odd_shift_num, 100, &dz);
    iv_t odd13_lo = iv_add(iv_rat(-938514403, 100000000, &dz), shift_iv);
    iv_t odd13_hi = iv_add(iv_rat(-938514402, 100000000, &dz), shift_iv);
    iv_t A_lo, C_lo, A_hi, C_hi;
    double t_dummy;
    if (!eval_outward_iv(odd13_lo, iv_pt(0.0), 'D', cfg->rec_N, 0, &A_lo, &C_lo, &t_dummy) ||
        !eval_outward_iv(odd13_hi, iv_pt(0.0), 'D', cfg->rec_N, 0, &A_hi, &C_hi, &t_dummy)) {
        if (!quiet) printf("FAIL[%s]: free odd recurrence failed\n", cfg->label);
        return 1;
    }
    iv_t U_lo = iv_add(A_lo, iv_mul(half_bd, C_lo));
    iv_t U_hi = iv_add(A_hi, iv_mul(half_bd, C_hi));
    if (!(U_lo.hi < 0.0 && U_hi.lo > 0.0)) {
        if (!quiet) printf("FAIL[%s]: free D odd bracket at beta=-13/20 failed\n", cfg->label);
        return 1;
    }

    iv_t ev_lo = iv_rat(246740110, 100000000, &dz);
    iv_t ev_hi = iv_rat(246740111, 100000000, &dz);
    iv_t Ae_lo, Ce_lo, Ae_hi, Ce_hi;
    if (!eval_outward_iv(ev_lo, iv_pt(0.0), 'D', cfg->rec_N, 0, &Ae_lo, &Ce_lo, &t_dummy) ||
        !eval_outward_iv(ev_hi, iv_pt(0.0), 'D', cfg->rec_N, 0, &Ae_hi, &Ce_hi, &t_dummy)) {
        if (!quiet) printf("FAIL[%s]: free even recurrence failed\n", cfg->label);
        return 1;
    }
    if (!(Ce_lo.lo > 0.0 && Ce_hi.hi < 0.0)) {
        if (!quiet) printf("FAIL[%s]: free D even bracket failed\n", cfg->label);
        return 1;
    }

    iv_t Gamma0_13 = iv_sub(ev_lo, odd13_hi);
    if (!(Gamma0_13.lo > iv_rat(1185, 100, &dz).hi)) {
        if (!quiet) printf("FAIL[%s]: Gamma(0) > 11.85 failed\n", cfg->label);
        return 1;
    }

    /* 3. Interval jet propagation for (D, -13/20), (D, -1/2), (N, -1/2) */
    iv_t odd_13_iv = iv_hull(odd13_lo.lo, odd13_hi.hi);
    iv_t ev_d_iv = iv_hull(ev_lo.lo, ev_hi.hi);
    iv_t e1pp_13, e2pp_13, gpp_13, d1, d2, d3;
    if (!eval_jet_iv(odd_13_iv, beta_d, 'D', cfg->rec_N, cfg->jet_sign_sabotage, &e1pp_13, &d1, &d2, &d3) ||
        !eval_jet_iv(ev_d_iv, beta_d, 'D', cfg->rec_N, cfg->jet_sign_sabotage, &e2pp_13, &d1, &d2, &d3)) {
        if (!quiet) printf("FAIL[%s]: jet_iv failed for (D, -13/20)\n", cfg->label);
        return 1;
    }
    gpp_13 = iv_sub(e2pp_13, e1pp_13);
    if (!(gpp_13.lo > iv_rat(41401, 100000000, &dz).hi && gpp_13.hi < iv_rat(41403, 100000000, &dz).lo)) {
        if (!quiet) printf("FAIL[%s]: Gamma''(0) enclosure for (D, -13/20) failed ([%a, %a])\n", cfg->label, gpp_13.lo, gpp_13.hi);
        return 1;
    }

    /* (D, -1/2) */
    iv_t half_bm = iv_rat(-1, 4, &dz);
    iv_t odd_dm_lo = iv_rat(-1597842882LL, 100000000LL, &dz);
    iv_t odd_dm_hi = iv_rat(-1597842881LL, 100000000LL, &dz);
    if (!eval_outward_iv(odd_dm_lo, iv_pt(0.0), 'D', cfg->rec_N, 0, &A_lo, &C_lo, &t_dummy) ||
        !eval_outward_iv(odd_dm_hi, iv_pt(0.0), 'D', cfg->rec_N, 0, &A_hi, &C_hi, &t_dummy)) {
        return 1;
    }
    U_lo = iv_add(A_lo, iv_mul(half_bm, C_lo));
    U_hi = iv_add(A_hi, iv_mul(half_bm, C_hi));
    if (!(U_lo.hi < 0.0 && U_hi.lo > 0.0)) {
        if (!quiet) printf("FAIL[%s]: free D odd bracket at beta=-1/2 failed\n", cfg->label);
        return 1;
    }
    iv_t e1pp_dm, e2pp_dm, gpp_dm;
    if (!eval_jet_iv(iv_hull(odd_dm_lo.lo, odd_dm_hi.hi), beta_m, 'D', cfg->rec_N, cfg->jet_sign_sabotage, &e1pp_dm, &d1, &d2, &d3) ||
        !eval_jet_iv(ev_d_iv, beta_m, 'D', cfg->rec_N, cfg->jet_sign_sabotage, &e2pp_dm, &d1, &d2, &d3)) {
        return 1;
    }
    gpp_dm = iv_sub(e2pp_dm, e1pp_dm);
    if (!(gpp_dm.lo > iv_rat(-1001365, 100000000, &dz).hi && gpp_dm.hi < iv_rat(-1001363, 100000000, &dz).lo)) {
        if (!quiet) printf("FAIL[%s]: Gamma''(0) enclosure for (D, -1/2) failed ([%a, %a])\n", cfg->label, gpp_dm.lo, gpp_dm.hi);
        return 1;
    }

    /* (N, -1/2) */
    iv_t odd_nm_lo = iv_rat(-1602136952LL, 100000000LL, &dz);
    iv_t odd_nm_hi = iv_rat(-1602136951LL, 100000000LL, &dz);
    if (!eval_outward_iv(odd_nm_lo, iv_pt(0.0), 'N', cfg->rec_N, 0, &A_lo, &C_lo, &t_dummy) ||
        !eval_outward_iv(odd_nm_hi, iv_pt(0.0), 'N', cfg->rec_N, 0, &A_hi, &C_hi, &t_dummy)) {
        return 1;
    }
    U_lo = iv_add(A_lo, iv_mul(half_bm, C_lo));
    U_hi = iv_add(A_hi, iv_mul(half_bm, C_hi));
    if (!(U_lo.hi < 0.0 && U_hi.lo > 0.0)) {
        if (!quiet) printf("FAIL[%s]: free N odd bracket at beta=-1/2 failed\n", cfg->label);
        return 1;
    }
    iv_t e1pp_nm, e2pp_nm, gpp_nm;
    if (!eval_jet_iv(iv_hull(odd_nm_lo.lo, odd_nm_hi.hi), beta_m, 'N', cfg->rec_N, cfg->jet_sign_sabotage, &e1pp_nm, &d1, &d2, &d3) ||
        !eval_jet_iv(iv_pt(0.0), beta_m, 'N', cfg->rec_N, cfg->jet_sign_sabotage, &e2pp_nm, &d1, &d2, &d3)) {
        return 1;
    }
    gpp_nm = iv_sub(e2pp_nm, e1pp_nm);
    if (!(gpp_nm.lo > iv_rat(-13790664, 100000000, &dz).hi && gpp_nm.hi < iv_rat(-13790663, 100000000, &dz).lo)) {
        if (!quiet) printf("FAIL[%s]: Gamma''(0) enclosure for (N, -1/2) failed ([%a, %a])\n", cfg->label, gpp_nm.lo, gpp_nm.hi);
        return 1;
    }

    if (dz) return 1;

    if (!quiet) {
        printf("PASS[%s]: Theorem 3 & Theorem 4 certified (outward binary64 intervals, N=%d)\n", cfg->label, cfg->rec_N);
        for (int idx = 0; idx < 3; ++idx) {
            printf("  E=%-6s: F=[%a, %a] diag1=[%a, %a] tail_max=%a\n",
                E_names[idx], F_res[idx].lo, F_res[idx].hi,
                diag1_res[idx].lo, diag1_res[idx].hi, tmax_res[idx]);
        }
        printf("  free(D,-13/20): Gamma(0).lo=%a (> 11.85), Gamma''(0)=[%a, %a]\n",
            Gamma0_13.lo, gpp_13.lo, gpp_13.hi);
        printf("  free(D,-1/2):   Gamma''(0)=[%a, %a]\n", gpp_dm.lo, gpp_dm.hi);
        printf("  free(N,-1/2):   E2''=[%a, %a], Gamma''(0)=[%a, %a]\n",
            e2pp_nm.lo, e2pp_nm.hi, gpp_nm.lo, gpp_nm.hi);
    }
    return 0;
}

static int run_selftest(void) {
    cert_cfg_t control = { 30, 81, 0, 0, "control" };
    cert_cfg_t mutants[4] = {
        { 5,  81, 0, 0, "sabotage_tilt_t5" },
        { 30, 12, 0, 0, "sabotage_trunc_N12" },
        { 30, 81, 1, 0, "sabotage_jet_sign" },
        { 30, 81, 0, 1, "sabotage_odd_bracket" }
    };

    int ctrl_rc = run_certificate(&control, 1);
    if (ctrl_rc != 0) printf("SELFTEST FAIL: unsabotaged control failed (rc=%d)\n", ctrl_rc);
    if (ctrl_rc != 0) return 1;
    printf("SELFTEST PASS: unsabotaged control accepted (rc=0)\n");

    for (int i = 0; i < 4; ++i) {
        int m_rc = run_certificate(&mutants[i], 1);
        if (m_rc == 0) printf("SELFTEST FAIL: sabotaged mutant %s was wrongly accepted (rc=0)\n", mutants[i].label);
        if (m_rc == 0) return 1;
        printf("SELFTEST PASS: sabotaged mutant %s rejected (rc=%d)\n", mutants[i].label, m_rc);
    }
    printf("SELFTEST ALL PASS (1 control + 4 sabotaged mutants)\n");
    return 0;
}

int main(int argc, char **argv) {
    if (argc > 1 && strcmp(argv[1], "--selftest") == 0) {
        return run_selftest();
    }
    cert_cfg_t nominal = { 30, 81, 0, 0, "nominal" };
    return run_certificate(&nominal, 0);
}
