"""Generate publication figures for the 1D delta'-interaction fundamental gap paper.

Uses only numpy, mpmath, and matplotlib (zero scipy dependency).
Outputs PNG (220 dpi) and PDF into ../figures/.
"""
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import mpmath as mp
import numpy as np

OUT = Path(__file__).resolve().parent.parent / "figures"
BLUE, ORANGE, GREEN, GREY = "#0072B2", "#D55E00", "#009E73", "#555555"

plt.rcParams.update({
    "font.family": "serif",
    "mathtext.fontset": "cm",
    "font.size": 9.5,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "legend.frameon": False,
    "pdf.fonttype": 42,
})


def save(fig, name):
    OUT.mkdir(parents=True, exist_ok=True)
    for ext in ("pdf", "png"):
        meta = {"CreationDate": None} if ext == "pdf" else None
        fig.savefig(OUT / f"{name}.{ext}", dpi=220, bbox_inches="tight", metadata=meta)
    plt.close(fig)


def bisect_root(f, a, b, tol=1e-11, max_iter=70):
    fa, fb = f(a), f(b)
    for _ in range(max_iter):
        m = 0.5 * (a + b)
        fm = f(m)
        if fm == 0.0 or 0.5 * (b - a) < tol:
            return m
        if fa * fm <= 0.0:
            b, fb = m, fm
        else:
            a, fa = m, fm
    return 0.5 * (a + b)


def shoot_gap_D(beta_f, t_f, e1_hint=None, e2_hint=None):
    """Outward Taylor shooting for Dirichlet outer BC at V(x) = t*x."""
    mp.mp.dps = 25
    b_mp = mp.mpf(beta_f)
    t_mp = mp.mpf(t_f)

    def F_val(E_v):
        E_mp = mp.mpf(E_v)

        def ac(s_mp):
            am3, am2, am1 = mp.mpf(0), mp.mpf(0), mp.mpf(1)
            sA, sC = mp.mpf(1), mp.mpf(1)
            c1 = s_mp - E_mp
            for n in range(2, 76):
                an = (c1 * am2 - s_mp * am3) / (n * (n - 1))
                sA += an
                sC += n * an
                am3, am2, am1 = am2, am1, an
            return sA, sC

        Ap, Cp = ac(t_mp)
        Am, Cm = ac(-t_mp)
        return float(Cp * Cm + (Cp * Am + Cm * Ap) / b_mp)

    if e1_hint is not None and e2_hint is not None:
        a1, b1 = e1_hint - 3.5, e1_hint + 1.5
        a2, b2 = e2_hint - 3.5, e2_hint + 1.5
        if F_val(a1) * F_val(b1) <= 0.0 and F_val(a2) * F_val(b2) <= 0.0:
            r1 = bisect_root(F_val, a1, b1, tol=1e-10)
            r2 = bisect_root(F_val, a2, b2, tol=1e-10)
            return r2 - r1, r1, r2

    grid = np.linspace(-t_f - 15.0, 5.0 + 0.2 * t_f, 70)
    vals = [F_val(e) for e in grid]
    roots = []
    for i in range(len(grid) - 1):
        if vals[i] * vals[i + 1] <= 0.0:
            roots.append(bisect_root(F_val, float(grid[i]), float(grid[i + 1])))
            if len(roots) == 2:
                break
    return roots[1] - roots[0], roots[0], roots[1]


def jet_curvature_at_beta(beta_f, bc="D"):
    """35-digit Dalgarno-Lewis jet curvature Gamma''(0) at s = 0 for -2 < beta < 0."""
    mp.mp.dps = 35
    b_mp = mp.mpf(beta_f)
    if bc == "D":
        # Unique positive root of tanh(k) + (beta/2)*k = 0 for -2 < beta < 0
        kap = bisect_root(lambda k: float(mp.tanh(k) + (b_mp / 2) * k), 1e-4, 20.0, tol=1e-13)
        kap = mp.findroot(lambda k: mp.tanh(k) + (b_mp / 2) * k, mp.mpf(kap))
        e1 = -(kap**2)
        e2 = (mp.pi / 2) ** 2
    else:
        kap = bisect_root(lambda k: float(k * mp.tanh(k) + 2 / b_mp), 1e-4, 20.0, tol=1e-13)
        kap = mp.findroot(lambda k: k * mp.tanh(k) + 2 / b_mp, mp.mpf(kap))
        e1 = -(kap**2)
        e2 = mp.mpf(0)

    def epp(E_mp):
        N = 81
        a = [[mp.mpf(0)] * 4 for _ in range(N + 1)]
        if bc == "D":
            a[1][0] = mp.mpf(1)
        else:
            a[0][0] = mp.mpf(1)
        for n in range(2, N + 1):
            den = n * (n - 1)
            a[n][0] = (-E_mp * a[n - 2][0]) / den
            t3_0 = a[n - 3][0] if n >= 3 else mp.mpf(0)
            t3_1 = a[n - 3][1] if n >= 3 else mp.mpf(0)
            a[n][1] = (-E_mp * a[n - 2][1] + a[n - 2][0] - t3_0) / den
            a[n][2] = (-E_mp * a[n - 2][2] + a[n - 2][1] - t3_1) / den
            a[n][3] = (-E_mp * a[n - 2][3] - a[n - 2][0]) / den
        A = [sum(a[n][k] for n in range(N + 1)) for k in range(4)]
        C = [sum(n * a[n][k] for n in range(1, N + 1)) for k in range(4)]
        U = [A[k] + (b_mp / 2) * C[k] for k in range(4)]
        num = -2 * (U[2] * C[0] + U[0] * C[2] - U[1] * C[1])
        den = U[3] * C[0] + U[0] * C[3]
        return num / den

    return float(epp(e2) - epp(e1))


def fem_gap(beta, t, bc="D", N=200):
    """Piecewise-linear Galerkin FEM for V(x) = t*(x+1)."""
    h = 1.0 / N
    dim = 2 * (N + 1)
    K = np.zeros((dim, dim))
    M = np.zeros((dim, dim))
    g1 = 0.5 - 0.5 / np.sqrt(3.0)
    g2 = 0.5 + 0.5 / np.sqrt(3.0)
    for offset, x0 in ((0, -1.0), (N + 1, 0.0)):
        for e in range(N):
            xa = x0 + e * h
            i0, i1 = offset + e, offset + e + 1
            K[i0, i0] += 1.0 / h
            K[i0, i1] -= 1.0 / h
            K[i1, i0] -= 1.0 / h
            K[i1, i1] += 1.0 / h
            for s in (g1, g2):
                pt = xa + s * h
                w = 0.5 * h
                p0, p1 = 1.0 - s, s
                vv = t * (pt + 1.0)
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
    L = np.linalg.cholesky(M)
    Linv = np.linalg.inv(L)
    evals = np.linalg.eigvalsh(Linv @ K @ Linv.T)
    return float(evals[1] - evals[0])


def make_fig1():
    """Fig 1: Non-monotone shooting curve Gamma(t) at beta = -13/20 (D) and local zoom."""
    ts = np.linspace(0.0, 60.0, 61)
    gs_list = []
    e1_h, e2_h = -9.385144, 2.467401
    for t in ts:
        g, e1_h, e2_h = shoot_gap_D(-0.65, t, e1_h, e2_h)
        gs_list.append(g)
    gs = np.array(gs_list)
    g0 = gs[0]

    ts_z = np.linspace(0.0, 13.0, 27)
    gs_z_list = []
    e1_h, e2_h = -9.385144, 2.467401
    for t in ts_z:
        g, e1_h, e2_h = shoot_gap_D(-0.65, t, e1_h, e2_h)
        gs_z_list.append(g)
    gs_z = np.array(gs_z_list)
    gpp = 0.000414022325
    quad_z = 0.5 * gpp * (ts_z**2)

    fig, (ax, bx) = plt.subplots(1, 2, figsize=(6.9, 2.95))

    ax.axhspan(10.20, g0, color=ORANGE, alpha=0.09, lw=0)
    ax.plot(ts, gs, color=BLUE, lw=1.6, label=r"$\Gamma(V_t; -13/20)$")
    ax.axhline(g0, color=GREY, lw=0.95, ls="--")
    ax.axhline(11.5, color=ORANGE, lw=0.95, ls=":")
    g30 = gs[30]
    ax.plot([30.0], [g30], "o", ms=4.8, color=ORANGE)
    ax.annotate(
        r"certified dip $< 11.5$" "\n" r"($t=30$, $\Gamma \approx 11.266$)",
        xy=(30.0, g30),
        xytext=(33.0, 10.65),
        fontsize=8.0,
        color=ORANGE,
        ha="center",
        va="center",
        arrowprops={"arrowstyle": "-", "color": ORANGE, "lw": 0.8},
    )
    ax.text(2.0, g0 + 0.14, r"$\Gamma(0) \approx 11.853$", fontsize=8.2, color=GREY)
    ax.text(2.0, 11.44, r"bound $23/2 = 11.5$", fontsize=8.2, color=ORANGE, va="top")
    ax.set(xlim=(0, 60), ylim=(10.20, 15.8), xlabel=r"tilt amplitude $t$", ylabel=r"fundamental gap $\Gamma$")
    ax.legend(loc="upper left")

    bx.axhline(0.0, color=GREY, lw=0.9, ls="--")
    bx.plot(ts_z, gs_z - g0, color=BLUE, lw=1.6, label=r"$\Gamma(t) - \Gamma(0)$")
    bx.plot(ts_z, quad_z, color=ORANGE, lw=1.3, ls="--", label=r"$\frac{1}{2}\Gamma''(0)t^2$ ($\Gamma''(0) > 0$)")
    bx.set(xlim=(0, 13), ylim=(-0.025, 0.036), xlabel=r"tilt amplitude $t$", ylabel=r"gap shift $\Gamma(t) - \Gamma(0)$")
    bx.legend(loc="lower left", fontsize=8.2)

    fig.tight_layout(w_pad=2.2)
    save(fig, "fig1_nonmonotone_dip")


def make_fig2():
    """Fig 2: Local gap curvature Gamma''(0) vs beta and large-tilt Airy convergence."""
    betas = np.linspace(-1.20, -0.35, 35)
    curv_D = [jet_curvature_at_beta(b, "D") for b in betas]
    curv_N = [jet_curvature_at_beta(b, "N") for b in betas]

    mp.mp.dps = 25
    c_D = float(mp.findroot(lambda z: mp.airyai(-z), 4.088) - mp.findroot(lambda z: mp.airyai(-z), 2.338))
    c_N = float(mp.findroot(lambda z: mp.airyai(-z, derivative=1), 3.248) - mp.findroot(lambda z: mp.airyai(-z, derivative=1), 1.019))

    ts = np.array([20, 40, 80, 160, 320, 640, 1280, 2560, 5120], dtype=float)
    r_D_neg = [fem_gap(-0.65, t, "D", N=220) / (t ** (2.0 / 3.0)) for t in ts]
    r_D_pos = [fem_gap(1.0, t, "D", N=220) / (t ** (2.0 / 3.0)) for t in ts]
    r_N_neg = [fem_gap(-0.65, t, "N", N=220) / (t ** (2.0 / 3.0)) for t in ts]
    r_N_pos = [fem_gap(1.0, t, "N", N=220) / (t ** (2.0 / 3.0)) for t in ts]

    fig, (ax, bx) = plt.subplots(1, 2, figsize=(6.9, 2.95))

    ax.axhline(0.0, color=GREY, lw=0.9, ls=":")
    ax.plot(betas, curv_D, color=BLUE, lw=1.5, label=r"Dirichlet ($\mathrm{D}$)")
    ax.plot(betas, curv_N, color=ORANGE, lw=1.5, ls="--", label=r"Neumann ($\mathrm{N}$)")
    ax.plot([-0.65], [0.00041402], "o", ms=4.5, color=BLUE)
    ax.plot([-0.50], [-0.01001364], "s", ms=4.5, color=BLUE)
    ax.plot([-0.50], [-0.13790663], "s", ms=4.5, color=ORANGE)
    ax.annotate(r"$\beta=-13/20$ ($\Gamma''>0$)", xy=(-0.65, 0.00041), xytext=(-0.78, 0.036),
                fontsize=7.8, color=BLUE, arrowprops={"arrowstyle": "-", "color": BLUE, "lw": 0.7})
    ax.annotate(r"$\beta=-1/2$ ($\mathrm{N}$)", xy=(-0.50, -0.1379), xytext=(-1.02, -0.125),
                fontsize=7.8, color=ORANGE, arrowprops={"arrowstyle": "-", "color": ORANGE, "lw": 0.7})
    ax.set(xlim=(-1.20, -0.35), ylim=(-0.18, 0.06), xlabel=r"coupling $\beta$", ylabel=r"local curvature $\Gamma''(0)$")
    ax.legend(loc="lower left", fontsize=8.2)

    bx.axhline(c_D, color=BLUE, lw=0.9, ls=":")
    bx.axhline(c_N, color=ORANGE, lw=0.9, ls=":")
    bx.plot(ts, r_D_neg, "-o", ms=3.0, color=BLUE, lw=1.3, label=r"$\mathrm{D},\,\beta=-13/20$")
    bx.plot(ts, r_D_pos, "--", color=GREEN, lw=1.2, label=r"$\mathrm{D},\,\beta=+1$")
    bx.plot(ts, r_N_neg, "-s", ms=3.0, color=ORANGE, lw=1.3, label=r"$\mathrm{N},\,\beta=-13/20$")
    bx.plot(ts, r_N_pos, "-.", color=GREY, lw=1.1, label=r"$\mathrm{N},\,\beta=+1$")
    bx.text(320, c_D + 0.04, r"$a_2 - a_1 \approx 1.750$", fontsize=8.0, color=BLUE)
    bx.text(320, c_N + 0.04, r"$a'_2 - a'_1 \approx 2.229$", fontsize=8.0, color=ORANGE)
    bx.set(xscale="log", xlim=(18, 6000), ylim=(0.90, 2.55), xlabel=r"tilt amplitude $t$", ylabel=r"$\Gamma(V_t;\beta)\,/\,t^{2/3}$")
    bx.legend(loc="lower right", fontsize=7.6, ncol=1)

    fig.tight_layout(w_pad=2.2)
    save(fig, "fig2_local_curvature_and_airy")


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    print("wrote", ", ".join(sorted(p.name for p in OUT.glob("fig*"))))
