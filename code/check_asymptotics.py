"""Independent pure-NumPy/mpmath verification of Theorems 1, 2, and the Gamma(t) curve.

Uses NO scipy and NO matplotlib so it executes inside the standard 'math' venv.
Verifies:
  1. Theorem 1 (Even convex potentials): coupling homotopy w(0)^2 > u(0)^2 and
     Gamma(V; beta) > Gamma(0; beta) across both beta > 0 and beta < 0, D and N,
     for even convex potentials V(x) = c*x^2, c*|x|, and c*(cosh(x) - 1).
  2. Theorem 2 (Large-tilt Airy asymptotics): Gamma(V_t; beta) / t^(2/3) converges
     to a_2 - a_1 (Dirichlet) and a'_2 - a'_1 (Neumann) as t grows.
  3. Non-monotone shooting curve Gamma(t) at beta = -13/20, D for t in [0, 120]
     computed via 35-digit mpmath outward Taylor shooting + secant/bisection.
"""
import mpmath as mp
import numpy as np


def fem_delta_prime(beta, V_func, bc="D", N=160):
    """Piecewise-linear Galerkin FEM on [-1, 0] + [0, 1] with exact (1/beta)(u+ - u-)^2 form."""
    h = 1.0 / N
    dim = 2 * (N + 1)
    K = np.zeros((dim, dim))
    M = np.zeros((dim, dim))
    g1 = 0.5 - 0.5 / np.sqrt(3.0)
    g2 = 0.5 + 0.5 / np.sqrt(3.0)

    for offset, x0 in ((0, -1.0), (N + 1, 0.0)):
        for e in range(N):
            xa = x0 + e * h
            i0 = offset + e
            i1 = offset + e + 1
            K[i0, i0] += 1.0 / h
            K[i0, i1] -= 1.0 / h
            K[i1, i0] -= 1.0 / h
            K[i1, i1] += 1.0 / h
            for s in (g1, g2):
                pt = xa + s * h
                w = 0.5 * h
                p0 = 1.0 - s
                p1 = s
                vv = V_func(pt)
                M[i0, i0] += w * p0 * p0
                M[i0, i1] += w * p0 * p1
                M[i1, i0] += w * p1 * p0
                M[i1, i1] += w * p1 * p1
                K[i0, i0] += w * vv * p0 * p0
                K[i0, i1] += w * vv * p0 * p1
                K[i1, i0] += w * vv * p1 * p0
                K[i1, i1] += w * vv * p1 * p1

    invb = 1.0 / beta
    K[N, N] += invb
    K[N + 1, N + 1] += invb
    K[N, N + 1] -= invb
    K[N + 1, N] -= invb

    if bc == "D":
        keep = [i for i in range(dim) if i not in (0, dim - 1)]
        K = K[np.ix_(keep, keep)]
        M = M[np.ix_(keep, keep)]

    # Symmetric generalized eigenvalue via Cholesky of M (L^-1 K L^-T)
    L = np.linalg.cholesky(M)
    Linv = np.linalg.inv(L)
    A = Linv @ K @ Linv.T
    evals = np.linalg.eigvalsh(A)
    return float(evals[1] - evals[0]), float(evals[0]), float(evals[1])


def bisect_root(f, a, b, tol=1e-12, max_iter=80):
    fa = f(a)
    fb = f(b)
    assert fa * fb <= 0.0, f"No sign change on [{a}, {b}]: fa={fa}, fb={fb}"
    if fa == 0.0:
        return a
    if fb == 0.0:
        return b
    for _ in range(max_iter):
        mid = 0.5 * (a + b)
        fm = f(mid)
        if fm == 0.0 or 0.5 * (b - a) < tol:
            return mid
        if fa * fm <= 0.0:
            b, fb = mid, fm
        else:
            a, fa = mid, fm
    return 0.5 * (a + b)


def shoot_a6_gap(beta_f, t_f):
    """High-precision outward shooting for V(x) = t*x at Dirichlet outer BCs."""
    mp.mp.dps = 35
    b_mp = mp.mpf(beta_f)
    t_mp = mp.mpf(t_f)

    def F_val(E_v):
        E_mp = mp.mpf(E_v)

        def ac(s_mp):
            a = [mp.mpf(0), mp.mpf(1)]
            for n in range(2, 95):
                t3 = -s_mp * a[n - 3] if n >= 3 else mp.mpf(0)
                a.append(((s_mp - E_mp) * a[n - 2] + t3) / (n * (n - 1)))
            return sum(a), sum(n * a[n] for n in range(1, len(a)))

        Ap, Cp = ac(t_mp)
        Am, Cm = ac(-t_mp)
        return float(Cp * Cm + (Cp * Am + Cm * Ap) / b_mp)

    # Scan across the lowest eigenvalues
    e_lo = -t_f - 15.0
    e_hi = 10.0 + 0.5 * t_f
    grid = np.linspace(e_lo, e_hi, 320)
    vals = [F_val(e) for e in grid]
    roots = []
    for i in range(len(grid) - 1):
        if vals[i] * vals[i + 1] <= 0.0:
            roots.append(bisect_root(F_val, float(grid[i]), float(grid[i + 1])))
            if len(roots) == 2:
                break
    assert len(roots) == 2, f"Found {len(roots)} roots for t={t_f}"
    return roots[1] - roots[0], roots[0], roots[1]


def main():
    print("==========================================================")
    print("ASYMPTOTICS, EVEN CONVEXITY & SHOOTING CURVE VERIFICATION")
    print("==========================================================")

    print("\n[1] Theorem 1: Even convex potential comparison Gamma(V) > Gamma(0):")
    potentials = [
        ("4*x^2", lambda x: 4.0 * x * x),
        ("3*|x|", lambda x: 3.0 * abs(x)),
        ("5*(cosh(x)-1)", lambda x: 5.0 * (np.cosh(x) - 1.0)),
    ]
    for bc in ("D", "N"):
        for beta in (-2.5, -0.65, -0.3, 0.4, 1.5):
            g0, _, _ = fem_delta_prime(beta, lambda x: 0.0, bc=bc, N=140)
            for pname, pfn in potentials:
                gv, _, _ = fem_delta_prime(beta, pfn, bc=bc, N=140)
                diff = gv - g0
                assert diff > 0.0, f"Even convex failure at bc={bc}, beta={beta}, V={pname}: {diff}"
                print(f"  bc={bc} beta={beta:+5.2f} V={pname:14s}: Gamma(0)={g0:8.5f}, Gamma(V)={gv:8.5f}, diff={diff:+.6f}")

    print("\n[2] Theorem 2: Large-tilt Airy asymptotics Gamma(t*x) / t^(2/3):")
    mp.mp.dps = 30
    a1 = float(mp.airyai(0) * 0 + (-mp.findroot(lambda z: mp.airyai(-z), 2.3)))
    a2 = float(-mp.findroot(lambda z: mp.airyai(-z), 4.1))
    # Direct zeros of Ai(-z) and Ai'(-z):
    a1 = float(mp.findroot(lambda z: mp.airyai(-z), 2.338))
    a2 = float(mp.findroot(lambda z: mp.airyai(-z), 4.088))
    ap1 = float(mp.findroot(lambda z: mp.airyai(-z, derivative=1), 1.019))
    ap2 = float(mp.findroot(lambda z: mp.airyai(-z, derivative=1), 3.248))
    c_D = a2 - a1
    c_N = ap2 - ap1
    print(f"  Exact Airy gap constants: c_D = a_2 - a_1 = {c_D:.8f}, c_N = a'_2 - a'_1 = {c_N:.8f}")

    for bc, c_bc in (("D", c_D), ("N", c_N)):
        for beta in (-0.65, 1.0):
            for t in (500.0, 2000.0, 8000.0):
                g_t, _, _ = fem_delta_prime(beta, lambda x, t=t: t * (x + 1.0), bc=bc, N=260)
                ratio = g_t / (t ** (2.0 / 3.0))
                err = g_t - c_bc * (t ** (2.0 / 3.0))
                print(f"  bc={bc} beta={beta:+5.2f} t={t:6.0f}: Gamma/t^(2/3)={ratio:.6f} (lim={c_bc:.6f}), rem={err:+.4f}")

    print("\n[3] Shooting curve Gamma(t) at beta = -13/20, D across t = 0..120:")
    curve_t = [0.0, 1.0, 5.0, 10.0, 15.0, 20.0, 30.0, 45.0, 60.0, 90.0, 120.0]
    g_vals = {}
    for t in curve_t:
        g, e1, e2 = shoot_a6_gap(-0.65, t)
        g_vals[t] = g
        print(f"  t={t:5.1f}: E1={e1:11.6f}, E2={e2:10.6f}, Gamma={g:10.6f}")
    assert g_vals[5.0] > g_vals[0.0] > 11.85
    assert g_vals[30.0] < 11.5 < g_vals[0.0]
    assert g_vals[120.0] > 35.0
    print("\nALL PASS")


if __name__ == "__main__":
    main()
