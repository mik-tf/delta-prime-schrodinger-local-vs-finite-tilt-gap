---
title: "When a small push lies: spectral gaps across a jump"
description: "A plain-language introduction to the paper: pushing a quantum wire gently can widen the gap between its two lowest tones, even when a stronger push narrows it."
author: "Michaël Perreault"
date: "2026-12-31"
format: "article"
mainfont: "Latin Modern Roman"
mainfontoptions: "SmallCapsFont=Latin Modern Roman Caps"
sansfont: "Latin Modern Sans"
monofont: "Latin Modern Mono"
greekfont: "cmunrm.otf"
greekfontoptions: "BoldFont=cmunbx.otf,ItalicFont=cmunti.otf,BoldItalicFont=cmunbi.otf"
toc: false
header_footer_policy: "all"
footer: "© 2026 Michaël Perreault · CC BY 4.0"
pageof: true
date_footer: "YYYY-MM-DD"
header-includes:
  - \usepackage{float}
  - \floatplacement{figure}{H}
header_title: "When a small push lies"
---

**Abstract.** A vibrating wire or quantum particle in a box has a lowest tone and a second tone. The difference between their two energies is the fundamental gap. Push the middle of the wire gently with a symmetric bowl-shaped potential, and the gap always widens. But place a sharp seam in the middle where the wave can jump across, and a strange twist appears: a tiny tilt can widen the gap, a huge tilt can widen it without bound, and yet a medium tilt in between can make the gap shrink below its resting value. This short guide explains why local tests near zero can mislead, without assuming specialized machinery. It accompanies a research paper that contains the proofs.

**Keywords.** Fundamental gap; point interactions; quantum wire; vibrating string; local stability; finite-tilt dip.

*Version 1.0.1, 2026-12-31. DOI: [10.5281/zenodo.25822599](https://doi.org/10.5281/zenodo.25822599). This text is licensed under CC BY 4.0.*

# The gap between the two lowest tones {#sec.tones}

Imagine a string stretched between two clamped endpoints at $-1$ and $1$. When it vibrates, it settles into standing waves with definite frequencies. In quantum mechanics, the squared frequency (or energy) of the $k$-th mode is an eigenvalue $\lambda_k$, and the difference $\Gamma = \lambda_2 - \lambda_1$ between the second and first energies is called the *fundamental gap*. The vibrating-string analogy describes positive eigenvalues; negative quantum energies do not correspond to ordinary real vibration frequencies.

When the string sits in a smooth potential $V(x)$, classical theorems of Ashbaugh and Benguria [AB89] and of Lavine [Lav94] show that convex potentials never narrow the classical fundamental gap, keeping it unchanged for constant potentials and widening it strictly whenever $V$ is non-constant. The lowest mode sits mostly in the middle and is lifted less relative to the second mode, or the restoring force separates the two modes further.

# A seam with a jump {#sec.seam}

Now cut the interval in half at $x = 0$ and glue the two pieces together with an unusual rule: the slopes on the left and right must match, $u'(0^+) = u'(0^-)$, while the height can jump in proportion to the slope, $u(0^+) - u(0^-) = \beta\, u'(0)$. Physicists call this a $\delta'$-interaction [AGHH05].

When $\beta$ is positive, jumping costs energy, so the lowest tone stays symmetric and smooth across the seam. When $\beta$ is negative, jumping *saves* energy, pulling the antisymmetric mode below the symmetric mode and creating a negative ground energy level $\lambda_1 < 0$ (for all $\beta < 0$ with free ends, and for $-2 < \beta < 0$ with clamped ends).

# Symmetric bowls are always safe {#sec.even}

Suppose we add any symmetric bowl-shaped potential, $V(-x) = V(x)$, that bends upward on $[-1, 1]$ (such as $V(x) = x^2$ or $V(x) = |x|$). Because $V$ is symmetric, every standing mode is either purely even or purely odd. On the half-interval $[0, 1]$, the even mode has a flat slope at $0$ and the odd mode satisfies a boundary condition determined by $\beta$.

A clean monotonicity argument shows that turning on any symmetric convex bowl never shrinks the gap: constant potentials keep the gap unchanged, while every non-constant symmetric convex bowl strictly widens the gap, whether $\beta$ is positive or negative. In the symmetric world, the fundamental gap never drops below its flat value.

# Why a small tilt can lie {#sec.tilt}

What happens if we tilt the interval sideways with a linear potential $V_t(x) = t(x + 1)$? At huge tilt $t$, the particle gets squeezed hard against the left wall at $x = -1$, far away from the seam at $x = 0$. Near that wall, the seam barely matters, and the gap grows as $t^{2/3}$, governed by the universal zeros of the Airy function.

To test whether *every* positive tilt $t > 0$ widens the gap, a natural first check is the second derivative $\Gamma''(0)$ at $t = 0$. Since $V_t$ shifts symmetrically up to a constant, $\Gamma'(0) = 0$. If $\Gamma''(0) > 0$, a small tilt widens the gap. Near $\beta = -1/2$, $\Gamma''(0)$ is already negative, so small tilts shrink the gap immediately.

At $\beta = -13/20$ with clamped endpoints, however, $\Gamma''(0) \approx +0.000414 > 0$: small tilts up to $t \approx 10.3$ really do widen the gap! Yet as $t$ reaches $30$, the tilted mode leans into the negative-$\beta$ seam on one side before the Airy wall squeezes it away. The gap plunges from $\Gamma(0) \approx 11.853$ down to $\Gamma(30) \approx 11.266 < 11.5$, before climbing back above $\Gamma(0)$ near $t \approx 43.6$ and growing like $t^{2/3}$.

![Fundamental gap $\Gamma(V_t; -13/20)$ under clamped endpoints. Left: the curve starts at $\Gamma(0) \approx 11.853$, dips below the certified bound $11.5$ at $t = 30$, and later climbs like $t^{2/3}$. Right: zoom near $t = 0$, where the upward quadratic approximation (dashed) misses the downturn.\label{fig:intro_dip}](../figures/fig1_nonmonotone_dip.png){width=96%}

<!-- audio-description
Figure 1 has two panels. Left panel: fundamental gap versus tilt amplitude t from 0 to 60 at coupling beta = -13/20. The blue curve starts at 11.853, drops below the dotted orange threshold 11.5 around t = 30 (marked with an orange dot at Gamma approx 11.266), and rises steeply past 15 at t = 60. Right panel: zoom near t = 0 to 13 showing the gap change rising gently along the dashed orange quadratic tangent until t around 7, then turning negative past t = 10.3.
-->

Even though the tilted wire eventually regains a wide gap once the particle is pressed completely against the left wall, the intermediate dip between $t \approx 10.3$ and $t \approx 43.6$ demonstrates that a positive initial curvature test cannot protect against finite-amplitude gap loss.

# How the result is proved and checked {#sec.checked}

Proving that $\Gamma(30) < 11.5$ without relying on uncertified floating-point guesses requires exact bookkeeping. Shifting the tilt by a constant to the centered potential $30x = V_{30}(x) - 30$ (which leaves the gap unchanged) and integrating outward from both endpoints by an exact degree-81 Taylor recurrence produces values at the origin whose signs certify that no eigenvalue of the centered operator lies below $-12.8$ and that both of its lowest two eigenvalues lie below $-1.3$. Combined with exact rational bounds on $\Gamma(0)$ and $\Gamma''(0)$, this turns the finite-tilt dip into a theorem. The algebraic inequalities and finite degree-81 rational recurrence checks are verified in Lean 4 and cross-checked with a zero-libm C99 interval program and exact Python arithmetic.

# Scope {#sec.scope}

The theorems cover the $\delta'$-interaction transfer law on $(-1, 1)$ with Dirichlet or Neumann outer boundary conditions, proving safety for all continuous even convex potentials, $t^{2/3}$ growth for large affine tilts, and explicit counterexamples separating local stability from global behavior. Non-symmetric convex potentials at positive couplings or at negative couplings stronger than $-13/20$, as well as uniqueness of curvature sign-change points, lie outside the scope of this work.

# Concluding remarks {#sec.conclusion}

Even in a one-dimensional Sturm-Liouville problem, a point seam with a jump discontinuity separates local perturbation theory from global spectral behavior. Passing the local curvature test at zero tilt and growing as $t^{2/3}$ at infinity is not enough to forbid a finite-amplitude dip in between.

# Use of AI {#sec.ai .unnumbered}

ChatGPT (OpenAI), Claude (Anthropic), Gemini (Google), Grok (xAI) and Qwen (Alibaba) were used in December 2026, under the author's direction, for drafting, figures and checks.

# Read the research paper {#sec.read .unnumbered}

*Local Convex Stability versus Finite-Tilt Fundamental Gap Loss for the One-Dimensional $\delta'$-Interaction Schrödinger Operator*, Michaël Perreault. Research paper, version 1.0, 2026-12-30 (in the same archive as this text). It contains the exact statements, the proofs, the Lean 4 project, the C99 certifier, and the Python scripts.

# References {#sec.refs .unnumbered}

- **[AB89]** M. S. Ashbaugh, R. D. Benguria, *Optimal lower bound for the gap between the first two eigenvalues of one-dimensional Schrödinger operators with symmetric single-well potentials*, Proc. Amer. Math. Soc. **105** (1989), no. 2, 419-424, doi:10.1090/S0002-9939-1989-0942630-X.
- **[AGHH05]** S. Albeverio, F. Gesztesy, R. Høegh-Krohn, H. Holden, *Solvable Models in Quantum Mechanics*, 2nd ed., AMS Chelsea Publishing, Providence, RI, 2005, doi:10.1090/chel/350.
- **[Lav94]** R. Lavine, *The eigenvalue gap for one-dimensional convex potentials*, Proc. Amer. Math. Soc. **121** (1994), no. 3, 815-821, doi:10.1090/S0002-9939-1994-1185270-4.
