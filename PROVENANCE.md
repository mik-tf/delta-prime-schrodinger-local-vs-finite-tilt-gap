# Provenance

This file records how the paper, its formal Lean 4 development, its zero-libm C99 certifier, and its Python cross-checks were constructed and audited. The numerical checks can be repeated from `code/` (`make check`, `make c99`), and the Lean development from `lean/` (`make lean`).

- **Author model family:** Gemini (Google)
- **Referee model family:** ChatGPT (OpenAI)
- **Priority auditor model family:** ChatGPT (OpenAI)
- **Writing reviewer model family:** Qwen (Alibaba)

## Timeline

| Date | Step |
|:--|:--|
| December 2026 | Derivation of even-convex Robin-homotopy monotonicity, Airy large-tilt localization, degree-81 outward rational recurrence at $t=30$, and Dalgarno-Lewis jets at $\beta=-13/20$ and $\beta=-1/2$. |
| December 2026 | Literature search (`lit-check` and cross-family adversarial priority audit) checking proof bodies and intermediate estimates across related works. |
| 30 December 2026 | Standalone Lean 4 formalization (`0 sorry`, `0 native_decide`, `leanchecker` exit 0), zero-libm C99 interval certifier (`-O0 == -O2 == UBSan`, 4 sabotage mutants), Python checks, publication figures, manuscript, and companion introduction, version 1.0. |

## Unformalized-Prose Lemma Inventory

The implementation module `lean/DeltaPrimeGap.lean` and verification script `lean/AxiomsCheck.lean` build with zero `sorry`, zero `native_decide`, `leanchecker` exit code `0`, and standard axioms `[propext, Classical.choice, Quot.sound]`, formalising the algebraic Schur complement and negative trace vector (`trace_matrix_pos`, `trace_matrix_neg_dir`), continuous even convex half-line monotonicity (`even_convex_half_nondec`), conditional rational jet quotient comparison assuming cross-multiplication bounds (`jet_curvature_cmp`), the Cauchy geometric tail perturbation bound (`evalF_tail_perturbation`), and the computable finite degree-81 exact rational outward recurrence with contraction/tail bounds, positivity of $A_\pm$ and $\mathrm{diag}_1$ at $E \in \{-64/5, -10\}$, and finite determinant margins $F_{81} \mp m$ at $E \in \{-64/5, -10, -13/10\}$, $\beta = -13/20$, $s = \pm 30$ (`recurrence_F_signs`). The separate specification template `lean/Challenge.lean` retains six specification `sorry` placeholders audited against `DeltaPrimeGap` by `lean-challenge-check`. The analytical spectral-theory steps below and concrete rational jet computations are proved in prose in `paper.md` (and cross-checked in Python/C99) and were checked line-by-line by the independent referee family **ChatGPT (OpenAI)**:

- **Proposition 1 (`prop.domain`, new):** KLMN form boundedness via 1D Sobolev trace interpolation on $\mathcal{H}^1_{\mathrm{pw}}$, characterization of $\mathrm{Dom}(H_{\beta,V})$, spectral simplicity via Wronskian transfer across $x=0$, parity decomposition into half-interval Neumann/Robin sectors, and strict Cauchy interlacing $\mu_1^{\mathrm{R}}(\alpha) < \mu_1^{\mathrm{D}} < \mu_2^{\mathrm{R}}(\alpha)$ (checked by ChatGPT (OpenAI)).
- **Lemma 2 (`lem.robin_trace`, new):** Sturm positivity on $[0,1)$, continuous extension of $w/u$ to $x=1$ under Dirichlet BCs, Wronskian sign-change integration on $[0,x_0]$ and $[x_0,1]$, and $L^2$-normalization forcing $w(0)^2 > u(0)^2$ for non-constant nondecreasing $V$ (checked by ChatGPT (OpenAI)).
- **Theorem 1 (`thm.even_convex`, new):** Analytic eigenvalue derivative $\partial_\alpha \mu_1^{\mathrm{R}}(\alpha; V) = u_{\alpha,V}(0)^2$ (Hellmann-Feynman, citing `[Kat95]`) integrated over $(0, 2/\beta)$ or $(2/\beta, 0)$ (checked by ChatGPT (OpenAI)).
- **Theorem 2 (`thm.airy`, new):** Left-endpoint Airy trial-function upper bound and piecewise IMS localization lower bound controlling the $\delta'$ jump term near $x=0$ via $t(x+1) \ge t/2$ and Sobolev trace interpolation, yielding $\Gamma(V_t;\beta) = c_{\mathrm{BC}} t^{2/3} + O(1)$ (checked by ChatGPT (OpenAI)).
- **Lemma 2 (`lem.trace`, new, analytical integration-by-parts & Morse-index upper bound):** Riccati substitution $q_\pm = \widetilde{u}_\pm'/\widetilde{u}_\pm$, Hardy boundary decay at $x \to 1^-$ under Dirichlet BCs, and Courant-Fischer min-max step on the codimension-one subspace $v(0^-) = 0$ yielding $\lambda_1 < E < \lambda_2$ (checked by ChatGPT (OpenAI); algebraic Schur identity and negative direction vector formalised in Lean 4).
- **Lemma 3(2) (`lem.recurrence`, new, nodal exclusion part):** Convexity $u_+'' > 0$ at $s = +30$ and Dirichlet Poincare nodal lower bound $2\pi/\sqrt{20} > 1$ combined with $A_- > 0$ at $s = -30$ for $E \in \{-64/5, -10\}$ (checked by ChatGPT (OpenAI); exact finite recurrence, contraction bounds, positivity of $A_\pm$ and $\mathrm{diag}_1$ at $E \in \{-64/5, -10\}$, and finite determinant margins $F_{81} \mp m$ formalised in Lean 4, combined with `evalF_tail_perturbation` and analytical tail estimates to establish the signs of $F$).
- **Section 6 (`eq. (5)-(7)`, new, jet derivation & Neumann closed form):** Analytic factorization of $F(E_0+\varepsilon, s)$ around $s=0$, Dalgarno-Lewis ODE $w(x) = x^3/6 - x/2 - \beta/4$ for $(\mathrm{N}, E_0=0, \beta<0)$ yielding $\lambda_2''(0) = -4/15 - \beta/4$, Cauchy polydisk majorant bounds on $|s| \le 1, |\varepsilon| \le 1$, and concrete rational interval bracket evaluations for the three witnesses (checked by ChatGPT (OpenAI); conditional quotient cross-multiplication comparison step formalised in `jet_curvature_cmp`).

## Cross-Family Adversarial Priority Audit

- **Priority auditor model family:** ChatGPT (OpenAI)
- **Scope checked:** Beyond titles and abstracts, the cross-family audit examined the accessible full **proof bodies** and **intermediate estimates** of `[AB89]` (Proposition 1 Wronskian quotient comparison), `[Lav94]` (Section 3 linear-scaling and half-line Airy cutoff proof), `[AC11]` (Theorems 1.3 and 1.5 log-concavity comparison), `[EP09]` (Lemma 4.1 and eq. (4.2) deriving $\kappa\tanh\kappa = -2/\beta$ on degree-two star graphs), `[Kur96]` (self-adjoint transfer-matrix classification eqs. (43)-(47)), `[Kat95]` (Ch. VI Thm 1.33 form boundedness and Ch. VII Sec. 4 analytic families), and the foundational 1987 paper of Gesztesy and Holden (*J. Phys. A* **20**, 5157-5177, Theorem 2.1 one-centre $\delta'$ spectral calculation underlying `[AGHH05]` Ch. I.4), whereas the full texts of the `[AGHH05]` second-edition monograph and `[BEKS94]` were assessed from accessible chapter contents, secondary/bibliographic records, and publication metadata due to paywall/offline access limits.
- **Finding:** Qualified clearance (accessible proof bodies examined; full-text verification of `[AGHH05]` and `[BEKS94]` remains open due to offline archive access limits). Direct methodological overlap in accessible intermediate estimates (`[AB89]` Wronskian mechanism, `[Lav94]` linear scaling, `[EP09]` free Neumann bound equation) is explicitly credited in `paper.md`. No anticipation of Theorem 1, Theorem 2's $\delta'$-jump IMS estimate, or the local-versus-finite-tilt separation of Theorems 3-4 was identified in the examined material.

## Not done

- No human referee has examined the proof.
- The analytical spectral-theory steps listed in the inventory above are verified on paper and cross-checked numerically rather than formalised in Lean 4.
- Global characterization of all non-symmetric convex potentials satisfying $\Gamma(V;\beta) \ge \Gamma(0;\beta)$ for $\beta > 0$ or $\beta < -13/20$, as well as global uniqueness of zeros of $\beta \mapsto \Gamma''(0)$, lies outside the scope of this work.
- The zero-libm C99 interval certifier covers binary64 intervals (`N=81`) independently of the Python exact-rational and Lean 4 checks; Python `check_asymptotics.py` evaluates finite ranges of potentials and tilts.

## Authorship

The author is Michaël Perreault. The use of AI is stated in the paper.
