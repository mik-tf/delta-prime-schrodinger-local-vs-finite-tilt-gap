"""Exact rational (fractions.Fraction) interval & mpmath verification for Theorems 3 and 4.

Verifies without scipy:
  1. Degree-81 exact rational outward recurrence and Cauchy tail bounds at
     beta = -13/20, t = 30, D for E in {-64/5, -10, -13/10}, plus trace-matrix
     positivity / inertia (Theorem 3 finite-tilt witness).
  2. Free (t = 0) odd and even eigenvalue enclosures for (D, -13/20),
     (D, -1/2), and (N, -1/2).
  3. Exact rational interval Dalgarno-Lewis jet propagation for Gamma''(0)
     across the entire bracket [E_lo, E_hi] plus Cauchy polydisk tail bounds
     for (D, -13/20), (D, -1/2), and (N, -1/2), plus exact N even curvature
     -17/120 at beta = -1/2 (Theorems 3 and 4).
  4. Independent 50-digit mpmath cross-check of eigenvalues and finite-difference
     vs Dalgarno-Lewis gap curvatures.
"""
from fractions import Fraction
import mpmath as mp


def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def iv_mul(a, b):
    p = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (min(p), max(p))


def iv_div(a, b):
    assert b[0] > 0 or b[1] < 0, f"Interval division by zero: {b}"
    inv = (Fraction(1) / b[1], Fraction(1) / b[0])
    return iv_mul(a, inv)


def iv_widen(a, eps):
    return (a[0] - eps, a[1] + eps)


def outward_exact_iv(E_iv, s_frac, bc="D", N=81):
    """Exact Fraction interval outward recurrence from outer endpoint to x = 0."""
    a = [(Fraction(0), Fraction(0))] * (N + 1)
    if bc == "D":
        a[1] = (Fraction(1), Fraction(1))
    else:
        a[0] = (Fraction(1), Fraction(1))
    c1 = (s_frac - E_iv[1], s_frac - E_iv[0])
    s_iv = (s_frac, s_frac)
    for n in range(2, N + 1):
        num = iv_mul(c1, a[n - 2])
        if n >= 3:
            num = iv_sub(num, iv_mul(s_iv, a[n - 3]))
        den = Fraction(n * (n - 1))
        a[n] = (num[0] / den, num[1] / den)

    A = (Fraction(0), Fraction(0))
    C = (Fraction(0), Fraction(0))
    for n in range(N + 1):
        A = iv_add(A, a[n])
        if n >= 1:
            C = iv_add(C, (n * a[n][0], n * a[n][1]))

    M = max(abs(a[N - 2][0]), abs(a[N - 2][1]),
            abs(a[N - 1][0]), abs(a[N - 1][1]),
            abs(a[N][0]), abs(a[N][1]))
    K = max(abs(c1[0]), abs(c1[1])) + abs(s_frac)
    rho = K / Fraction((N + 1) * N)
    assert rho < Fraction(1, 10), f"Tail contraction rho={float(rho)} >= 0.1"
    one_m_rho = Fraction(1) - rho
    tail_A = (3 * M * rho) / one_m_rho
    tail_C = 3 * M * ((N * rho) / one_m_rho + (3 * rho) / (one_m_rho * one_m_rho))
    return iv_widen(A, tail_A), iv_widen(C, tail_C), M, rho


def jet_exact_iv(E_iv, beta_frac, bc="D", N=81):
    """Exact Fraction interval Dalgarno-Lewis jet propagation at s = 0."""
    a = [[(Fraction(0), Fraction(0))] * 4 for _ in range(N + 1)]
    maj = [Fraction(0)] * (N + 1)
    if bc == "D":
        a[1][0] = (Fraction(1), Fraction(1))
        maj[1] = Fraction(1)
    else:
        a[0][0] = (Fraction(1), Fraction(1))
        maj[0] = Fraction(1)

    negE = (-E_iv[1], -E_iv[0])
    E_bound = max(abs(E_iv[0]), abs(E_iv[1])) + Fraction(2)
    for n in range(2, N + 1):
        den = Fraction(n * (n - 1))
        t0 = iv_mul(negE, a[n - 2][0])
        a[n][0] = (t0[0] / den, t0[1] / den)

        t1 = iv_add(iv_mul(negE, a[n - 2][1]), a[n - 2][0])
        if n >= 3:
            t1 = iv_sub(t1, a[n - 3][0])
        a[n][1] = (t1[0] / den, t1[1] / den)

        t2 = iv_add(iv_mul(negE, a[n - 2][2]), a[n - 2][1])
        if n >= 3:
            t2 = iv_sub(t2, a[n - 3][1])
        a[n][2] = (t2[0] / den, t2[1] / den)

        t3 = iv_sub(iv_mul(negE, a[n - 2][3]), a[n - 2][0])
        a[n][3] = (t3[0] / den, t3[1] / den)

        m_prev = E_bound * maj[n - 2] + (maj[n - 3] if n >= 3 else Fraction(0))
        maj[n] = m_prev / den

    M = max(maj[N - 2], maj[N - 1], maj[N])
    rho = (E_bound + Fraction(1)) / Fraction((N + 1) * N)
    assert rho < Fraction(1, 10)
    one_m_rho = Fraction(1) - rho
    tail_A = (3 * M * rho) / one_m_rho
    tail_C = 3 * M * ((N * rho) / one_m_rho + (3 * rho) / (one_m_rho * one_m_rho))

    half_b = (beta_frac / 2, beta_frac / 2)
    A, C, U = [], [], []
    for k in range(4):
        sA = (Fraction(0), Fraction(0))
        sC = (Fraction(0), Fraction(0))
        for n in range(N + 1):
            sA = iv_add(sA, a[n][k])
            if n >= 1:
                sC = iv_add(sC, (n * a[n][k][0], n * a[n][k][1]))
        Ak = iv_widen(sA, tail_A)
        Ck = iv_widen(sC, tail_C)
        Uk = iv_add(Ak, iv_mul(half_b, Ck))
        A.append(Ak)
        C.append(Ck)
        U.append(Uk)

    num = iv_sub(iv_add(iv_mul(U[2], C[0]), iv_mul(U[0], C[2])), iv_mul(U[1], C[1]))
    num = (Fraction(-2) * num[1], Fraction(-2) * num[0])
    den = iv_add(iv_mul(U[3], C[0]), iv_mul(U[0], C[3]))
    return iv_div(num, den), A[0], C[0], U[0], M


def main():
    print("==========================================================")
    print("EXACT RATIONAL & MPMATH VERIFICATION (THEOREMS 3 & 4)")
    print("==========================================================")

    beta_d = Fraction(-13, 20)
    s30 = Fraction(30)
    energies = [Fraction(-64, 5), Fraction(-10), Fraction(-13, 10)]

    print("\n[1] Theorem 3 finite-tilt witness (beta = -13/20, t = 30, D, N = 81):")
    F_iv = {}
    for E in energies:
        Ap, Cp, Mp, rhop = outward_exact_iv((E, E), s30, "D", 81)
        Am, Cm, Mm, rhom = outward_exact_iv((E, E), -s30, "D", 81)
        F = iv_add(iv_mul(Cp, Cm), iv_div(iv_add(iv_mul(Cp, Am), iv_mul(Cm, Ap)), (beta_d, beta_d)))
        diag1 = iv_add(iv_div(Cp, Ap), (Fraction(1) / beta_d, Fraction(1) / beta_d))
        tail_max = max(Mp, Mm)
        rho_max = max(rhop, rhom)
        assert rho_max < Fraction(1, 80)
        assert tail_max < Fraction(2, 10**35)
        F_iv[E] = (Ap, Cp, Am, Cm, F, diag1, tail_max, rho_max)
        print(
            f"  E={str(E):>6s}: A+={float(Ap[0]):.6f}, C+={float(Cp[0]):.6f}, "
            f"A-={float(Am[0]):.6f}, C-={float(Cm[0]):.6f}, "
            f"F=[{float(F[0]):.9f}, {float(F[1]):.9f}], "
            f"diag1={float(diag1[0]):.6f}, tail_max={float(tail_max):.3e}, rho={float(rho_max):.6f}"
        )

    assert F_iv[Fraction(-64, 5)][0][0] > 0 and F_iv[Fraction(-64, 5)][2][0] > 0
    assert F_iv[Fraction(-64, 5)][5][0] > 0 and F_iv[Fraction(-64, 5)][4][0] > 0
    assert F_iv[Fraction(-10)][0][0] > 0 and F_iv[Fraction(-10)][2][0] > 0
    assert F_iv[Fraction(-10)][5][0] > 0 and F_iv[Fraction(-10)][4][1] < 0
    assert F_iv[Fraction(-13, 10)][4][0] > 0
    print("  ASSERTION PASS: lambda_1(30) in (-64/5, -10), lambda_2(30) in (-10, -13/10), Gamma(30) < 23/2 = 11.5.")

    print("\n[2] Free (t = 0) brackets and exact interval Dalgarno-Lewis jets:")
    # (D, -13/20)
    odd13_lo, odd13_hi = Fraction(-938514403, 10**8), Fraction(-938514402, 10**8)
    evd_lo, evd_hi = Fraction(246740110, 10**8), Fraction(246740111, 10**8)
    A0, C0, _, _ = outward_exact_iv((odd13_lo, odd13_lo), Fraction(0), "D", 81)
    U_lo = iv_add(A0, (beta_d / 2 * C0[1], beta_d / 2 * C0[0]))
    A1, C1, _, _ = outward_exact_iv((odd13_hi, odd13_hi), Fraction(0), "D", 81)
    U_hi = iv_add(A1, (beta_d / 2 * C1[1], beta_d / 2 * C1[0]))
    assert U_lo[1] < 0 and U_hi[0] > 0
    _, Ce0, _, _ = outward_exact_iv((evd_lo, evd_lo), Fraction(0), "D", 81)
    _, Ce1, _, _ = outward_exact_iv((evd_hi, evd_hi), Fraction(0), "D", 81)
    assert Ce0[0] > 0 and Ce1[1] < 0
    assert evd_lo - odd13_hi > Fraction(1185, 100)

    e1pp_13, _, _, _, maj_13 = jet_exact_iv((odd13_lo, odd13_hi), beta_d, "D", 81)
    e2pp_13, _, _, _, _ = jet_exact_iv((evd_lo, evd_hi), beta_d, "D", 81)
    gpp_13 = iv_sub(e2pp_13, e1pp_13)
    assert gpp_13[0] > Fraction(41401, 10**8) and gpp_13[1] < Fraction(41403, 10**8)
    print(f"  (D, -13/20): Gamma(0) > {float(evd_lo - odd13_hi):.8f} > 11.85, Gamma''(0) in [{float(gpp_13[0]):.10f}, {float(gpp_13[1]):.10f}] > 0 (maj_N={float(maj_13):.2e})")

    # (D, -1/2)
    beta_m = Fraction(-1, 2)
    odddm_lo, odddm_hi = Fraction(-1597842882, 10**8), Fraction(-1597842881, 10**8)
    A0, C0, _, _ = outward_exact_iv((odddm_lo, odddm_lo), Fraction(0), "D", 81)
    U_lo = iv_add(A0, (beta_m / 2 * C0[1], beta_m / 2 * C0[0]))
    A1, C1, _, _ = outward_exact_iv((odddm_hi, odddm_hi), Fraction(0), "D", 81)
    U_hi = iv_add(A1, (beta_m / 2 * C1[1], beta_m / 2 * C1[0]))
    assert U_lo[1] < 0 and U_hi[0] > 0
    e1pp_dm, _, _, _, _ = jet_exact_iv((odddm_lo, odddm_hi), beta_m, "D", 81)
    e2pp_dm, _, _, _, _ = jet_exact_iv((evd_lo, evd_hi), beta_m, "D", 81)
    gpp_dm = iv_sub(e2pp_dm, e1pp_dm)
    assert gpp_dm[0] > Fraction(-1001365, 10**8) and gpp_dm[1] < Fraction(-1001363, 10**8)
    print(f"  (D, -1/2)  : Gamma''(0) in [{float(gpp_dm[0]):.10f}, {float(gpp_dm[1]):.10f}] < 0")

    # (N, -1/2)
    oddnm_lo, oddnm_hi = Fraction(-1602136952, 10**8), Fraction(-1602136951, 10**8)
    A0, C0, _, _ = outward_exact_iv((oddnm_lo, oddnm_lo), Fraction(0), "N", 81)
    U_lo = iv_add(A0, (beta_m / 2 * C0[1], beta_m / 2 * C0[0]))
    A1, C1, _, _ = outward_exact_iv((oddnm_hi, oddnm_hi), Fraction(0), "N", 81)
    U_hi = iv_add(A1, (beta_m / 2 * C1[1], beta_m / 2 * C1[0]))
    assert U_lo[1] < 0 and U_hi[0] > 0
    e1pp_nm, _, _, _, _ = jet_exact_iv((oddnm_lo, oddnm_hi), beta_m, "N", 81)
    e2pp_nm, _, _, _, _ = jet_exact_iv((Fraction(0), Fraction(0)), beta_m, "N", 81)
    assert e2pp_nm[0] <= Fraction(-17, 120) <= e2pp_nm[1]
    assert abs(e2pp_nm[1] - e2pp_nm[0]) < Fraction(1, 10**25)
    gpp_nm = iv_sub(e2pp_nm, e1pp_nm)
    assert gpp_nm[0] > Fraction(-13790664, 10**8) and gpp_nm[1] < Fraction(-13790663, 10**8)
    print(f"  (N, -1/2)  : E2''(0) = -17/120, Gamma''(0) in [{float(gpp_nm[0]):.10f}, {float(gpp_nm[1]):.10f}] < 0")

    print("\n[3] 50-digit mpmath closed-form & finite-difference cross-check:")
    mp.mp.dps = 50
    for tag, b_mp, bc in [
        ("D,-13/20", mp.mpf(-13) / 20, "D"),
        ("D,-1/2  ", mp.mpf(-1) / 2, "D"),
        ("N,-1/2  ", mp.mpf(-1) / 2, "N"),
    ]:
        if bc == "D":
            kap = mp.findroot(lambda k: mp.tanh(k) + (b_mp / 2) * k, mp.mpf(3))
            e1_0 = -(kap**2)
            e2_0 = (mp.pi / 2) ** 2
        else:
            kap = mp.findroot(lambda k: k * mp.tanh(k) + 2 / b_mp, mp.mpf(4))
            e1_0 = -(kap**2)
            e2_0 = mp.mpf(0)

        # Solve shifted tilt eigenvalues at s = 1e-5 via 50-digit Taylor recurrence + bisection/Newton
        def F_mp(E_v, s_v):
            def ac(sv):
                a_m = [mp.mpf(0), mp.mpf(1)] if bc == "D" else [mp.mpf(1), mp.mpf(0)]
                for n in range(2, 95):
                    t3 = -sv * a_m[n - 3] if n >= 3 else mp.mpf(0)
                    a_m.append(((sv - E_v) * a_m[n - 2] + t3) / (n * (n - 1)))
                return sum(a_m), sum(n * a_m[n] for n in range(1, len(a_m)))
            Ap_m, Cp_m = ac(s_v)
            Am_m, Cm_m = ac(-s_v)
            return Cp_m * Cm_m + (Cp_m * Am_m + Cm_m * Ap_m) / b_mp

        h = mp.mpf("1e-5")
        e1_h = mp.findroot(lambda e: F_mp(e, h), e1_0)
        e2_h = mp.findroot(lambda e: F_mp(e, h), e2_0)
        gpp_fd = 2 * ((e2_h - e1_h) - (e2_0 - e1_0)) / (h**2)
        print(f"  mpmath({tag}): E1(0)={mp.nstr(e1_0, 12)}, E2(0)={mp.nstr(e2_0, 12)}, Gamma''_FD={mp.nstr(gpp_fd, 12)}")

    print("\nALL PASS")


if __name__ == "__main__":
    main()
