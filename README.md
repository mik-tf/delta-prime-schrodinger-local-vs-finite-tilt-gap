# Local Convex Stability versus Finite-Tilt Fundamental Gap Loss for the One-Dimensional delta'-Interaction Schrödinger Operator

Michaël Perreault, ORCID [0009-0003-0017-7658](https://orcid.org/0009-0003-0017-7658), Independent researcher.

Version 1.0.1, 2026-12-31. (DOI: [10.5281/zenodo.25822599](https://doi.org/10.5281/zenodo.25822599))

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25822599.svg)](https://doi.org/10.5281/zenodo.25822599)

We study the fundamental spectral gap $\Gamma(V;\beta)=\lambda_2(V;\beta)-\lambda_1(V;\beta)$ of the one-dimensional Schrödinger operator $H_{\beta,V}=-d^2/dx^2+V(x)$ on $L^2(-1,1)$ with a $\delta'$-interface at the origin ($u'(0^+)=u'(0^-)$, $u(0^+)-u(0^-)=\beta u'(0)$, $\beta\neq 0$) under Dirichlet (`D`) or Neumann (`N`) outer boundary conditions.

## Main results

- **Even convex comparison (Theorem 1).** For every $\beta\neq 0$, both outer boundary conditions `D` and `N`, and every continuous even convex potential $V$ on $[-1,1]$, $\Gamma(V;\beta)\ge\Gamma(0;\beta)$, with strict inequality whenever $V$ is non-constant.
- **Large-tilt Airy asymptotics (Theorem 2).** Fix $\beta\neq 0$ and `BC` in `{D, N}`, and let $V_t(x)=t(x+1)$. As $t\to\infty$, $\Gamma(V_t;\beta)=c_{\mathrm{BC}}\,t^{2/3}+O(1)$, where $c_{\mathrm{D}}=a_2-a_1$ and $c_{\mathrm{N}}=a'_2-a'_1$ are the gaps between the first two zeros of $\mathrm{Ai}(-z)$ and $\mathrm{Ai}'(-z)$.
- **Failure of the local second-derivative criterion (Theorem 3).** Under Dirichlet outer boundary conditions at $\beta=-13/20$, $\Gamma(0;-13/20)>11.85$ and exact rational jet propagation certifies positive local curvature $\Gamma''(0)\in(0.00041401,0.00041403)>0$. Nevertheless, at finite tilt $t=30$, a degree-81 outward Taylor recurrence and $2\times 2$ trace-matrix inertia certify $\lambda_1(30x;-13/20)\in(-64/5,-10)$ and $\lambda_2(30x;-13/20)\in(-10,-13/10)$ for the shifted potential $30x=V_{30}(x)-30$, giving $\Gamma(V_{30};-13/20)<23/2=11.5<11.85<\Gamma(0;-13/20)$.
- **Certified local failure witnesses (Theorem 4).** At $\beta=-1/2$, exact rational Dalgarno-Lewis jets certify $\Gamma''(0)\in(-0.01001365,-0.01001363)<0$ (`D`) and $\Gamma''(0)\in(-0.13790664,-0.13790663)<0$ (`N`, with exact $\lambda_2''(0)=-17/120$).

Determining the full class of asymmetric convex potentials satisfying global gap comparison for $\beta>0$ or $\beta<-13/20$, as well as proving global uniqueness of the curvature zeros in $\beta$, lies outside the scope of this paper.

## Contents

| Path | What it is |
|:--|:--|
| `paper.md`, `delta-prime-schrodinger-local-vs-finite-tilt-gap.pdf` | the research paper |
| `intro/intro.md`, `intro/intro.pdf` | a plain-language introduction |
| `lean/` | standalone Lean 4 project on Mathlib v4.36.0 |
| `code/` | zero-libm C99 interval certifier, exact Python checks, and figure script |
| `figures/` | the two figures, as PDF and PNG |
| `results/` | archived outputs of C99, Python, and Lean checks, plus file checksums |
| `PROVENANCE.md` | how the paper was made and what has not been done |

## Verification

```
pip install -r code/requirements.txt
make check      # exact rational & mpmath checks
make c99        # zero-libm C99 interval certifier + sabotage tests
make figures    # redraws the figures
make pdf        # needs pandoc and xelatex
make lean       # needs elan; fetches Mathlib cache, builds DeltaPrimeGap.lean, and runs AxiomsCheck.lean
```
(`leanchecker DeltaPrimeGap` can also be run separately where installed.)

The implementation module `lean/DeltaPrimeGap.lean` and verification script `lean/AxiomsCheck.lean` build with zero `sorry`, zero `native_decide`, `leanchecker` exit code `0`, and standard axioms `[propext, Classical.choice, Quot.sound]` across all six theorems, whose signatures match the separate specification-only template `lean/Challenge.lean` (which retains six specification `sorry` placeholders for signature auditing): trace-matrix Schur inequalities (`trace_matrix_pos`, `trace_matrix_neg_dir`), even convex monotonicity on `[0,1]` (`even_convex_half_nondec`), conditional rational jet quotient comparison (`jet_curvature_cmp`), algebraic tail perturbation (`evalF_tail_perturbation`), and the computable finite degree-81 outward recurrence with contraction/tail bounds, positivity of $A_\pm$ and $\mathrm{diag}_1$ at $E\in\{-64/5,-10\}$, and finite determinant margins $F_{81}\mp m$ at $E\in\{-64/5,-10,-13/10\}$ (`recurrence_F_signs`). The analytical spectral-theory steps (parity splitting, Wronskian homotopy, Agmon/Airy localization, Morse-index upper bound, and ODE identification) and concrete rational jet computations are proved in the paper and verified in `code/`.

## Cite as

Michaël Perreault, *Local Convex Stability versus Finite-Tilt Fundamental Gap Loss for the One-Dimensional delta'-Interaction Schrödinger Operator*, research paper, version 1.0.1, 2026. See `CITATION.cff`.

## Licenses

The text and figures are licensed under CC BY 4.0 (`LICENSE-paper.md`). The code and the Lean project are licensed under the MIT License (`LICENSE`).
