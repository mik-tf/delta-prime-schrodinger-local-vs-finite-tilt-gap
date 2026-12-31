---
title: "Local Convex Stability versus Finite-Tilt Fundamental Gap Loss for the One-Dimensional $\\delta'$-Interaction Schrödinger Operator"
pdftitle: "Local Convex Stability versus Finite-Tilt Fundamental Gap Loss for the One-Dimensional delta'-Interaction Schrödinger Operator"
description: "Every non-constant even convex potential strictly increases the fundamental gap of the 1D delta'-interaction Schrödinger operator for all nonzero couplings, and large affine tilts force Airy-scale growth. Yet at Dirichlet coupling -13/20, the local second derivative is positive while a finite tilt of amplitude 30 drops the gap below its free value."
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
header_title: "Local vs. finite-tilt gap for delta'-interactions"
---

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

**Abstract.** We study the fundamental spectral gap $\Gamma(V;\beta)=\lambda_2(V;\beta)-\lambda_1(V;\beta)$ of the one-dimensional Schrödinger operator $H_{\beta,V}=-d^2/dx^2+V(x)$ on $(-1,1)$ with a $\delta'$-interface at the origin ($u'(0^+)=u'(0^-)$, $u(0^+)-u(0^-)=\beta u'(0)$, $\beta\neq 0$) under Dirichlet (`D`) or Neumann (`N`) outer boundary conditions. First, for every $\beta\neq 0$ and every continuous even convex potential $V$, parity splitting and Wronskian monotonicity along a Robin coupling homotopy prove $\Gamma(V;\beta)\ge\Gamma(0;\beta)$, with strict inequality whenever $V$ is non-constant. Second, for fixed $\beta\neq 0$ and affine tilts $V_t(x)=t(x+1)$, localization at the left endpoint yields the Airy asymptotic law $\Gamma(V_t;\beta)=c_{\mathrm{BC}}\,t^{2/3}+O(1)$ as $t\to\infty$. Third, despite this large-tilt recovery, the local second-derivative test $\Gamma''(0)>0$ fails as a global Dirichlet safety criterion: at $\beta=-13/20$ (`D`), exact rational jet propagation gives $\Gamma''(0)\in(0.00041401,0.00041403)>0$, whereas a degree-81 outward Taylor recurrence and $2\times 2$ trace-matrix inertia certify $\lambda_1(30x)\in(-64/5,-10)$ and $\lambda_2(30x)\in(-10,-13/10)$ for the shifted potential $30x=V_{30}(x)-30$, so $\Gamma(V_{30};-13/20)<23/2=11.5<11.85<\Gamma(0;-13/20)$. Fourth, exact rational jets certify local gap failure at $\beta=-1/2$ for both `D` and `N`. The trace-matrix Schur inequalities, even-convex half-line monotonicity, conditional jet quotient comparisons, and degree-81 rational recurrence with Cauchy tail bounds are formalised in Lean 4 (`DeltaPrimeGap.lean`) and cross-checked with exact rational Python checks and a zero-libm C99 interval certifier.

**Keywords.** Fundamental gap, delta-prime interaction, Schrödinger operator, convex potential, Sturm-Liouville theory, certified rational bounds.

**MSC 2020.** 34L15 (primary); 34B24, 47E05, 81Q10 (secondary).

*Version 1.0.1, 2026-12-31. DOI: [10.5281/zenodo.25822599](https://doi.org/10.5281/zenodo.25822599). Research paper. The text is licensed under CC BY 4.0; the accompanying code is MIT-licensed.*

```{=latex}
\newtheorem{proposition}[theorem]{Proposition}
\theoremstyle{remark}
\newtheorem{remark}[theorem]{Remark}
```

# Introduction {#sec.intro}

## The fundamental gap with a derivative jump {#sec.question}

For a smooth potential $V$ on a bounded interval $(-1,1)$, the fundamental spectral gap $\Gamma(V)=\lambda_2(V)-\lambda_1(V)$ of the Dirichlet Schrödinger operator $-d^2/dx^2+V$ satisfies the Ashbaugh-Benguria and Lavine comparison theorems: when $V$ is symmetric and single-well [AB89] or convex [Lav94; AC11], $\Gamma(V)\ge\Gamma(0)$, with equality only for constant potentials. Introducing a singular point interaction at the origin can break or invert this convexity comparison. While a repulsive $\delta$-interaction leaves wavefunctions continuous and penalizes the symmetric ground state, a $\delta'$-interaction introduces a discontinuity in the wavefunction proportional to the common slope at the origin,
$$u'(0^+)=u'(0^-),\qquad u(0^+)-u(0^-)=\beta\,u'(0)\qquad(\beta\neq 0). \tag{1}$$
Equivalently, the interface transfer matrix for $(u,u')^T$ across $x=0$ is $\bigl(\begin{smallmatrix}1 & \beta\\ 0 & 1\end{smallmatrix}\bigr)$. On the piecewise Sobolev space $\mathcal{H}^1_{\mathrm{pw}}=H^1(-1,0)\oplus H^1(0,1)$, with outer Dirichlet conditions $u(\pm 1)=0$ (`D`) or unconstrained Neumann traces (`N`), the associated quadratic form is
$$Q_{\beta,V}[u]=\int_{-1}^0 |u'|^2\,dx+\int_0^1 |u'|^2\,dx+\frac{1}{\beta}|u(0^+)-u(0^-)|^2+\int_{-1}^1 V(x)|u|^2\,dx. \tag{2}$$
Here $\beta>0$ imposes an energetic penalty on jumps across $0$, whereas $\beta<0$ rewards jumps and pulls the odd-parity state below the even-parity state, creating a negative bound state in `N` for all $\beta<0$ and in `D` for $-2<\beta<0$.

Because the $\delta'$ jump term is sensitive to asymmetry between the left and right halves of $(-1,1)$, linear tilts $V_t(x)=t(x+1)$ test whether convex potentials still increase the fundamental gap. One might hope that local stability at zero tilt, $\left.\frac{d^2}{dt^2}\Gamma(V_t;\beta)\right|_{t=0}>0$, separates safe couplings from unsafe ones. We prove here that this local criterion fails under Dirichlet outer boundary conditions: a coupling can have strictly positive gap curvature at $t=0$ and strictly larger gap at $t\to\infty$, yet drop strictly below $\Gamma(0;\beta)$ at an intermediate finite tilt.

## Main results {#sec.results}

Let $H_{\beta,V}$ be the self-adjoint operator on $L^2(-1,1)$ generated by $Q_{\beta,V}$ with outer boundary condition `BC` $\in\{\mathrm{D},\mathrm{N}\}$, simple eigenvalues $\lambda_1(V;\beta)<\lambda_2(V;\beta)<\dots$, and fundamental gap $\Gamma(V;\beta)=\lambda_2(V;\beta)-\lambda_1(V;\beta)$. Our first result establishes unconditional safety for every continuous even convex potential regardless of the sign of $\beta$.

```{=latex}
\begin{theorem}[Even convex comparison]\label{thm:even_convex}
```

For every $\beta\neq 0$, both outer boundary conditions $\mathrm{BC}\in\{\mathrm{D},\mathrm{N}\}$, and every continuous even convex potential $V:[-1,1]\to\mathbb{R}$ ($V(-x)=V(x)$),
$$\Gamma(V;\beta)\ge\Gamma(0;\beta),$$
with strict inequality whenever $V$ is non-constant.

```{=latex}
\end{theorem}
```

<!-- statement
id: thm.even_convex
label: PROVED
-->

In contrast to symmetric potentials, asymmetric affine tilts $V_t(x)=t(x+1)$ probe the non-symmetric sector. At large amplitude $t\to\infty$, the two lowest eigenfunctions localize near the left endpoint $x=-1$, away from the interface at $x=0$, recovering Airy-scale gap growth.

```{=latex}
\begin{theorem}[Large-tilt Airy asymptotics]\label{thm:airy}
```

Fix $\beta\neq 0$ and $\mathrm{BC}\in\{\mathrm{D},\mathrm{N}\}$, and let $V_t(x)=t(x+1)$ for $t>0$. As $t\to\infty$,
$$\Gamma(V_t;\beta)=c_{\mathrm{BC}}\,t^{2/3}+O(1),$$
where $c_{\mathrm{D}}=a_2-a_1\approx 1.74984$ is the gap between the first two zeros of $\mathrm{Ai}(-z)$ and $c_{\mathrm{N}}=a'_2-a'_1\approx 2.22940$ is the gap between the first two zeros of $\mathrm{Ai}'(-z)$. In particular, $\Gamma(V_t;\beta)\to\infty$ as $t\to\infty$.

```{=latex}
\end{theorem}
```

<!-- statement
id: thm.airy
label: PROVED
-->

Our central finding is that positive local curvature at $t=0$ combined with $t^{2/3}$ growth as $t\to\infty$ does not prevent a non-perturbative dip at finite tilt. Write $\Gamma''(0)=\left.\frac{d^2}{dt^2}\Gamma(V_t;\beta)\right|_{t=0}$.

```{=latex}
\begin{theorem}[Failure of the local second-derivative criterion]\label{thm:dip}
```

Consider the Dirichlet problem (`D`) at $\beta=-13/20$ with affine tilt $V_t(x)=t(x+1)$. At $t=0$, the free eigenvalues satisfy $\lambda_1(0)\in(-9.38514403,-9.38514402)$ and $\lambda_2(0)\in(2.46740110,2.46740111)$, so $\Gamma(0;-13/20)>11.85$, while exact rational jet propagation certifies positive local curvature:
$$\Gamma''(0)\in(0.00041401,0.00041403)>0.$$
Yet at finite tilt $t=30$, degree-81 outward rational recurrence with Cauchy tail bounds and $2\times 2$ trace-matrix inertia certify $\lambda_1(30x;-13/20)\in(-64/5,-10)$ and $\lambda_2(30x;-13/20)\in(-10,-13/10)$ for the shifted potential $30x=V_{30}(x)-30$ (equivalently $\lambda_1(V_{30};-13/20)\in(17.2,20)$ and $\lambda_2(V_{30};-13/20)\in(20,28.7)$), giving
$$\Gamma(V_{30};-13/20)<-\frac{13}{10}-\left(-\frac{64}{5}\right)=\frac{23}{2}=11.5<11.85<\Gamma(0;-13/20).$$

```{=latex}
\end{theorem}
```

<!-- statement
id: thm.dip
label: PROVED
certificate: results/check_exact.txt
-->

Closer to zero on the negative coupling axis, the local curvature itself turns negative under both Dirichlet and Neumann boundary conditions.

```{=latex}
\begin{theorem}[Certified local failure witnesses]\label{thm:witnesses}
```

At $\beta=-1/2$, exact rational Dalgarno-Lewis jet propagation certifies strictly negative gap curvature under both outer boundary conditions:
1. For Dirichlet (`D`), $\lambda_1(0)\in(-15.97842882,-15.97842881)$, $\lambda_2(0)\in(2.46740110,2.46740111)$, and $\Gamma''(0)\in(-0.01001365,-0.01001363)<0$.
2. For Neumann (`N`), $\lambda_1(0)\in(-16.02136952,-16.02136951)$, $\lambda_2(0)=0$, $\lambda_2''(0)=-17/120$, and $\Gamma''(0)\in(-0.13790664,-0.13790663)<0$.

```{=latex}
\end{theorem}
```

<!-- statement
id: thm.witnesses
label: PROVED
certificate: results/check_exact.txt
-->

## Relation to earlier work {#sec.related}

General spectral theory and self-adjoint realizations of one-dimensional $\delta'$-interactions are treated in the monograph of Albeverio, Gesztesy, Høegh-Krohn, and Holden [AGHH05] and in the singular-perturbation studies of Brasche, Exner, Kuperin, and Šeba [BEKS94]. Kurasov [Kur96] clarifies the distinction between the transfer-matrix $\delta'$ coupling (1) and alternative diagonal scale-jump conventions, while Exner and Post [EP09] analyze thin-manifold approximations of vertex couplings. In the accessible proof bodies of [AB89], [Lav94], [AC11], [Kur96], [EP09], and [Kat95], as well as the structural point-interaction formulations of [AGHH05] and [BEKS94], these works treat operator realizations, vertex approximations, and smooth-interval gap theorems without deriving the even-convex comparison, Airy large-tilt asymptotic, or local-versus-finite-tilt separation for 1D $\delta'$-interactions proved here.

Classical fundamental gap bounds on intervals without point interactions were proved by Ashbaugh and Benguria [AB89] for symmetric single-well potentials and by Lavine [Lav94] for general convex potentials, later extended to higher dimensions by Andrews and Clutterbuck [AC11]. For repulsive $\delta$-interactions (continuous $u$ with derivative jump $c u(0)$, $c\ge 0$), gap monotonicity in $c$ uses a midpoint trace derivative on the symmetric ground state. Here the $\delta'$ coupling flips which parity branch moves, drives an odd ground state for $\beta<0$, and produces the non-perturbative finite-tilt drop of Theorem \ref{thm:dip}.

# Domain, symmetry, and spectral ordering {#sec.domain}

Let $\mathcal{D}_{\mathrm{D}}=\{u\in H^1(-1,0)\oplus H^1(0,1):u(-1)=u(1)=0\}$ and $\mathcal{D}_{\mathrm{N}}=H^1(-1,0)\oplus H^1(0,1)$. On either half-interval $(a,b)$ of length $1$, standard one-dimensional Sobolev interpolation gives
$$|f(0)|^2\le \varepsilon\int_0^1 |f'|^2\,dx+\left(\frac{1}{\varepsilon}+1\right)\int_0^1 |f|^2\,dx\qquad\text{for all }\varepsilon>0,$$
obtained by integrating $\frac{d}{dx}((1-x)|f(x)|^2)$ on $(0,1)$ and applying Cauchy-Schwarz. Consequently, for any $\beta\neq 0$ and bounded real potential $V\in L^\infty(-1,1)$, the jump term satisfies $\left|\frac{1}{\beta}|u(0^+)-u(0^-)|^2\right|\le\frac{2}{|\beta|}(|u(0^+)|^2+|u(0^-)|^2)$ and is therefore infinitesimally form-bounded with respect to $\int_{-1}^0 |u'|^2+\int_0^1 |u'|^2$. By the KLMN theorem [Kat95], $Q_{\beta,V}$ is closed and semibounded below on $\mathcal{D}_{\mathrm{BC}}$, defining a unique self-adjoint operator $H_{\beta,V}$. Since $\mathcal{D}_{\mathrm{BC}}$ embeds compactly into $L^2(-1,1)$, $H_{\beta,V}$ has purely discrete spectrum accumulating only at $+\infty$.

```{=latex}
\begin{proposition}[Operator domain, simplicity, and parity ordering]\label{prop:domain}
```

Let $\beta\neq 0$, $\mathrm{BC}\in\{\mathrm{D},\mathrm{N}\}$, and $V\in L^\infty(-1,1)$ be real.
1. The domain $\mathrm{Dom}(H_{\beta,V})$ consists of functions $u\in H^2(-1,0)\oplus H^2(0,1)$ satisfying the outer boundary conditions at $\pm 1$ and the interface conditions (1).
2. Every eigenvalue of $H_{\beta,V}$ is simple.
3. If $V(-x)=V(x)$, reflection splits $H_{\beta,V}$ into the even and odd sectors, each isomorphic to a half-interval problem on $(0,1)$ with the outer $\mathrm{BC}$ at $1$ and, at $0^+$, Neumann condition $u'(0^+)=0$ (even) or Robin condition $u'(0^+)=\frac{2}{\beta}u(0^+)$ (odd). Writing $\mu_1^{\mathrm{N}}(V)<\mu_2^{\mathrm{N}}(V)<\dots$ and $\mu_1^{\mathrm{R}}(\alpha;V)<\mu_2^{\mathrm{R}}(\alpha;V)<\dots$ for the Neumann and Robin eigenvalues with $\alpha=2/\beta$, we have $\lambda_1=\mu_1^{\mathrm{N}}<\lambda_2=\mu_1^{\mathrm{R}}(2/\beta)$ when $\beta>0$, and $\lambda_1=\mu_1^{\mathrm{R}}(2/\beta)<\lambda_2=\mu_1^{\mathrm{N}}$ when $\beta<0$.

```{=latex}
\end{proposition}
```

<!-- statement
id: prop.domain
label: PROVED
-->

*Proof.* Testing against compactly supported functions in $H^1_0(-1,0)\oplus H^1_0(0,1)$ yields distributional regularity $u\in H^2(-1,0)\oplus H^2(0,1)$. Integrating by parts on $(-1,0)$ and $(0,1)$ for $u\in\mathrm{Dom}(H_{\beta,V})$ against test functions $v\in\mathcal{D}_{\mathrm{BC}}$ gives boundary terms $u'(0^-)v(0^-)-u'(0^+)v(0^+)+\frac{1}{\beta}(u(0^+)-u(0^-))(v(0^+)-v(0^-))$ at $x=0$, together with unrestricted outer traces forcing $u'(\pm 1)=0$ for `N`. Varying $v(0^+)$ and $v(0^-)$ independently forces $u'(0^+)=u'(0^-)=\frac{1}{\beta}(u(0^+)-u(0^-))$, establishing (1).

For simplicity, let $u,v$ be real eigenfunctions at the same eigenvalue $E$. Their Wronskian $W(u,v)=uv'-u'v$ is constant on $(-1,0)$ and $(0,1)$. By (1),
$$W(u,v)(0^+)=\bigl(u(0^-)+\beta u'(0)\bigr)v'(0)-u'(0)\bigl(v(0^-)+\beta v'(0)\bigr)=W(u,v)(0^-).$$
At $x=-1$, either $u(-1)=v(-1)=0$ (`D`) or $u'(-1)=v'(-1)=0$ (`N`), so $W(u,v)(-1)=0$. Thus $W(u,v)\equiv 0$, so $u$ and $v$ are linearly dependent.

When $V$ is even, reflection commutes with $H_{\beta,V}$. Even functions satisfy $u(0^+)=u(0^-)$ and hence $u'(0)=0$; odd functions satisfy $u(0^+)=-u(0^-)$ and hence $2u(0^+)=\beta u'(0^+)$, giving Robin parameter $\alpha=2/\beta$. For $\alpha\neq 0$, no eigenfunction can satisfy both $u(0^+)=0$ and $u'(0^+)=0$ without vanishing identically, so $\mu_k^{\mathrm{N}}(V)$ and $\mu_k^{\mathrm{R}}(\alpha;V)$ cannot coincide. As $\alpha$ varies continuously in $\mathbb{R}$, the analytic family $H_{\mathrm{R},V}^+(\alpha)$ generated by $\int_0^1(|u'|^2+V|u|^2)+\alpha|u(0^+)|^2$ has simple eigenvalues with derivative $\partial_\alpha\mu_k^{\mathrm{R}}(\alpha;V)=u_{\alpha,k}(0^+)^2>0$ by the Hellmann-Feynman theorem [Kat95]. At $\alpha=0$, $\mu_1^{\mathrm{R}}(0;V)=\mu_1^{\mathrm{N}}(V)$ and $\mu_2^{\mathrm{R}}(0;V)=\mu_2^{\mathrm{N}}(V)$. Moreover, restricting the form to the codimension-one subspace $\{u\in\mathcal{D}_{\mathrm{BC}}^+:u(0^+)=0\}$ yields the Dirichlet-at-$0$ half-interval problem with ground eigenvalue $\mu_1^{\mathrm{D}}(V)$. By Cauchy interlacing, $\mu_1^{\mathrm{R}}(\alpha;V)<\mu_1^{\mathrm{D}}(V)<\mu_2^{\mathrm{R}}(\alpha;V)$ holds for every $\alpha\in\mathbb{R}$, with strict inequalities because the Dirichlet ground state has nonzero slope at $0^+$ and therefore cannot satisfy $u'(0^+)=\alpha u(0^+)=0$. Taking $\alpha=0$ gives $\mu_1^{\mathrm{N}}(V)<\mu_1^{\mathrm{D}}(V)<\mu_2^{\mathrm{R}}(\alpha;V)$ for all $\alpha\in\mathbb{R}$. Since $\alpha\mapsto\mu_1^{\mathrm{R}}(\alpha;V)$ is strictly increasing, we conclude that $\lambda_1=\mu_1^{\mathrm{N}}<\lambda_2=\mu_1^{\mathrm{R}}(2/\beta)$ when $\beta>0$, and $\lambda_1=\mu_1^{\mathrm{R}}(2/\beta)<\lambda_2=\mu_1^{\mathrm{N}}$ when $\beta<0$. $\square$

At zero potential $V=0$, the even ground level is $\mu_1^{\mathrm{N}}(0)=\pi^2/4$ (`D`) or $0$ (`N`). For $\beta<0$, the odd ground state $\lambda_1(0)=-\kappa^2<0$ satisfies $\kappa\coth\kappa=-2/\beta$ in `D` (valid on $-2<\beta<0$, crossing zero at $\beta=-2$ and becoming positive $\tan q=-(\beta/2)q$ for $\beta<-2$) and $\kappa\tanh\kappa=-2/\beta$ in `N` (valid for all $\beta<0$, matching the degree-two vertex relation of [EP09, Lemma 4.1] after half-interval sign orientation).

# Even convex potentials {#sec.even}

We prove Theorem \ref{thm:even_convex} by combining even-convex half-line monotonicity with Wronskian comparison along the Robin coupling parameter $\alpha$. First, every continuous even convex function $V$ on $[-1,1]$ is nondecreasing on $[0,1]$: by symmetry and convexity, $V(0)\le\frac{1}{2}(V(x)+V(-x))=V(x)$ for all $x\in[0,1]$, and for $0\le x_1<x_2\le 1$, writing $x_1=(1-t)\cdot 0+t x_2$ with $t=x_1/x_2\in[0,1)$ yields $V(x_1)\le(1-t)V(0)+t V(x_2)\le V(x_2)$. This step is formalised in `even_convex_half_nondec` in `lean/`. Since adding a constant shifts all eigenvalues equally and leaves $\Gamma$ unchanged, we may assume $V(0)=0$, so $V$ is nondecreasing on $[0,1]$ and non-constant on $[0,1]$ whenever $V$ is non-constant on $[-1,1]$.

```{=latex}
\begin{lemma}[Robin trace comparison]\label{lem:robin_trace}
```

Let $V\in C([0,1])$ be nondecreasing, fix $\alpha\in\mathbb{R}$ and $\mathrm{BC}\in\{\mathrm{D},\mathrm{N}\}$, and let $w=u_{\alpha,V}$ and $u=u_{\alpha,0}$ be the positive $L^2(0,1)$-normalized ground states of $H_{\mathrm{R},V}^+(\alpha)$ and $H_{\mathrm{R},0}^+(\alpha)$. Then $w(0)^2\ge u(0)^2$, with strict inequality whenever $V$ is non-constant.

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.robin_trace
label: PROVED
-->

*Proof of Lemma \ref{lem:robin_trace}.* By Sturm oscillation, $u$ and $w$ have no zeros in $[0,1)$ (and satisfy $u(1)=w(1)=0$ with $u'(1)<0, w'(1)<0$ in `D`, or $u(1)>0, w(1)>0$ in `N`), so the ratio $w/u$ is continuous on $[0,1)$ and extends continuously to $[0,1]$ with finite positive limit $w'(1)/u'(1)$ in `D`. Consider the Wronskian $W(x)=u(x)w'(x)-u'(x)w(x)$ on $[0,1]$. At $x=0$, the shared Robin condition $u'(0)/u(0)=w'(0)/w(0)=\alpha$ gives $W(0)=0$; at $x=1$, the shared outer condition gives $W(1)=0$. Writing $E_V=\mu_1^{\mathrm{R}}(\alpha;V)$ and $E_0=\mu_1^{\mathrm{R}}(\alpha;0)$, we have
$$W'(x)=u(x)w''(x)-u''(x)w(x)=\bigl(V(x)-(E_V-E_0)\bigr)u(x)w(x).$$
If $V$ is constant, then $w=u$ and $w(0)^2=u(0)^2$. Suppose $V$ is non-constant and nondecreasing. Since $\int_0^1 W'(x)\,dx=W(1)-W(0)=0$ and $u w>0$ on $(0,1)$, the continuous nondecreasing function $V(x)-(E_V-E_0)$ cannot have constant sign on $(0,1)$ and cannot vanish identically. Thus there exists $x_0\in(0,1)$ such that $V(x)-(E_V-E_0)\le 0$ on $[0,x_0]$ and $V(x)-(E_V-E_0)\ge 0$ on $[x_0,1]$, with strict inequality on a subinterval of $(0,x_0)$ or $(x_0,1)$. Integrating from $0$ shows $W(x)=\int_0^x W'(t)\,dt\le 0$ on $[0,x_0]$, and integrating back from $1$ shows $W(x)=-\int_x^1 W'(t)\,dt\le 0$ on $[x_0,1]$; moreover $W(x_0)<0$. Because $(w/u)'=W/u^2\le 0$ on $(0,1)$ and $W(x_0)<0$, the extended ratio $w/u$ is nonincreasing on $[0,1]$ and satisfies $w(0)/u(0)>\lim_{x\to 1^-}w(x)/u(x)$ (in `D`, $w'(1)/u'(1)>0$; in `N`, $w(1)/u(1)>0$), adapting the classical Wronskian quotient argument of [AB89]. Since $\int_0^1\bigl((w(x)/u(x))^2-1\bigr)u(x)^2\,dx=\int_0^1 w^2-\int_0^1 u^2=0$, the strictly decreasing step forces $(w(0)/u(0))^2>1$, i.e., $w(0)^2>u(0)^2$. $\square$

*Proof of Theorem \ref{thm:even_convex}.* By Proposition \ref{prop:domain}(3) and the Hellmann-Feynman formula $\partial_\alpha\mu_1^{\mathrm{R}}(\alpha;V)=u_{\alpha,V}(0)^2$, the fundamental gap equals the integral over the coupling interval between $0$ and $2/\beta$:
$$\Gamma(V;\beta)=\int_{\alpha_{\min}}^{\alpha_{\max}} u_{\alpha,V}(0)^2\,d\alpha,$$
where $(\alpha_{\min},\alpha_{\max})=(0,2/\beta)$ when $\beta>0$ and $(2/\beta,0)$ when $\beta<0$. Subtracting $\Gamma(0;\beta)$ gives
$$\Gamma(V;\beta)-\Gamma(0;\beta)=\int_{\alpha_{\min}}^{\alpha_{\max}}\bigl(u_{\alpha,V}(0)^2-u_{\alpha,0}(0)^2\bigr)\,d\alpha.$$
By Lemma \ref{lem:robin_trace}, the integrand is nonnegative everywhere and strictly positive on the entire open interval $(\alpha_{\min},\alpha_{\max})$ whenever $V$ is non-constant. This proves $\Gamma(V;\beta)\ge\Gamma(0;\beta)$ with strict inequality for non-constant $V$. $\square$

# Large-tilt Airy asymptotics {#sec.airy}

We next prove Theorem \ref{thm:airy}, showing that for any fixed $\beta\neq 0$, an affine tilt $V_t(x)=t(x+1)$ always drives the fundamental gap to infinity at the $t^{2/3}$ Airy rate as $t\to\infty$.

*Proof of Theorem \ref{thm:airy}.* Let $H_{\mathrm{Airy}}^{\mathrm{BC}}$ be the self-adjoint realization of $-d^2/dy^2+y$ on $L^2(0,\infty)$ with boundary condition `BC` at $y=0$. Its eigenvalues are the simple increasing sequence $c_1^{\mathrm{BC}}<c_2^{\mathrm{BC}}<\dots$, where $c_k^{\mathrm{D}}=a_k$ are the zeros of $\mathrm{Ai}(-z)$ and $c_k^{\mathrm{N}}=a'_k$ are the zeros of $\mathrm{Ai}'(-z)$, and the normalized eigenfunctions $\phi_k(y)=\gamma_k\,\mathrm{Ai}(y-c_k^{\mathrm{BC}})$ decay super-exponentially as $y\to\infty$.

**Upper bound.** Adapting the linear-scaling cutoff argument of [Lav94, Section 3] to the left half-interval, choose a smooth cutoff $\chi\in C^\infty([0,\infty))$ with $\chi(y)=1$ for $y\le 1/2$ and $\chi(y)=0$ for $y\ge 3/4$. For $t>1$, define normalized trial functions on $[-1,1]$ by
$$\psi_k(x)=\begin{cases}t^{1/6}\chi(x+1)\,\phi_k\bigl(t^{1/3}(x+1)\bigr), & x\in[-1,0],\\ 0, & x\in(0,1].\end{cases}$$
Because $\chi(x+1)$ vanishes on $[-1/4,1]$, we have $\psi_k(0^-)=\psi_k(0^+)=0$, so $\psi_k\in\mathcal{D}_{\mathrm{BC}}$ with zero jump at the origin. Rescaling $y=t^{1/3}(x+1)\in[0,t^{1/3}]$, the factor $t^{1/6}$ ensures unit $L^2$ scaling and the super-exponential decay of $\phi_k$ and $\phi_k'$ on $[t^{1/3}/2,\infty)$ gives $\langle\psi_j,\psi_k\rangle=\delta_{jk}+O(e^{-c t^{1/2}})$ and $Q_{\beta,V_t}[\psi_j,\psi_k]=t^{2/3}c_k^{\mathrm{BC}}\delta_{jk}+O(e^{-c t^{1/2}})$ for $j,k\in\{1,2\}$. By the Rayleigh-Ritz min-max principle, $\lambda_k(V_t;\beta)\le c_k^{\mathrm{BC}}t^{2/3}+O(e^{-c t^{1/2}})$ for $k=1,2$.

**Lower bound.** Choose a smooth partition of unity $\eta_1^2+\eta_2^2=1$ on $[-1,1]$ with $\eta_1\equiv 1$ on $[-1,-1/2]$ and $\eta_1\equiv 0$ on $[-1/4,1]$, and set $C_0=\|\eta_1'\|^2_\infty+\|\eta_2'\|^2_\infty$. Because $\eta_1$ vanishes near $0$ and $\eta_2\equiv 1$ near $0$, every $u\in\mathcal{D}_{\mathrm{BC}}$ satisfies $(\eta_1 u)(0^\pm)=0$, $(\eta_2 u)(0^\pm)=u(0^\pm)$, and the piecewise IMS localization identity
$$\begin{aligned}
Q_{\beta,V_t}[u] &= \int_{-1}^0 |(\eta_1 u)'|^2\,dx+\int_{-1}^0 t(x+1)|\eta_1 u|^2\,dx \\
&\qquad +Q_{\beta,V_t}[\eta_2 u]-\int_{-1}^1 (|\eta_1'|^2+|\eta_2'|^2)|u|^2\,dx.
\end{aligned}$$
On $\mathrm{supp}(\eta_2)\subset[-1/2,1]$, we have $t(x+1)\ge t/2$. By the half-interval trace inequality in Section \ref{sec.domain} with $\varepsilon=|\beta|/4$, the $\delta'$ jump term satisfies $\frac{1}{\beta}|v(0^+)-v(0^-)|^2\ge-\frac{1}{2}(\int_{-1/2}^0 |v'|^2+\int_0^1 |v'|^2)-C(\beta)\|v\|^2$ for a constant $C(\beta)\ge 0$ independent of $t$. Hence
$$Q_{\beta,V_t}[\eta_2 u]\ge\left(\frac{t}{2}-C(\beta)\right)\|\eta_2 u\|^2.$$
Meanwhile, $\eta_1 u$ belongs to $H^1(-1,0)$ with Dirichlet condition at $0$ and outer `BC` at $-1$. Rescaling $y=t^{1/3}(x+1)$ maps this form to $t^{2/3}$ times the form of $-d^2/dy^2+y$ on $(0,t^{1/3})$ with Dirichlet condition at $t^{1/3}$, whose eigenvalues bound $c_k^{\mathrm{BC}}$ from below by domain monotonicity (extending by zero onto $(t^{1/3},\infty)$): $\mu_k^{\mathrm{BC}}(0,t^{1/3})\ge c_k^{\mathrm{BC}}$. Therefore, for $k=1,2$ and $t$ sufficiently large that $t/2-C(\beta)-C_0>c_2^{\mathrm{BC}}t^{2/3}$, choosing $u$ in the span of the first $k$ eigenfunctions of $H_{\beta,V_t}$ with $\|u\|=1$ and $\eta_1 u$ orthogonal to the first $k-1$ eigenfunctions of the left Dirichlet-at-0 problem gives
$$Q_{\beta,V_t}[u]\ge (c_k^{\mathrm{BC}}t^{2/3}-C_0)\|\eta_1 u\|^2+(t/2-C(\beta)-C_0)\|\eta_2 u\|^2\ge c_k^{\mathrm{BC}}t^{2/3}-C_0.$$
Combining the upper and lower bounds yields $\lambda_k(V_t;\beta)=c_k^{\mathrm{BC}}t^{2/3}+O(1)$ for $k=1,2$, and subtracting gives $\Gamma(V_t;\beta)=(c_2^{\mathrm{BC}}-c_1^{\mathrm{BC}})t^{2/3}+O(1)$. $\square$

# Non-monotone finite-tilt gap loss {#sec.dip}

We now prove Theorem \ref{thm:dip}. Because shifting a potential by a constant preserves the gap, we replace $V_t(x)=t(x+1)$ by the mean-zero tilt $V(x)=tx$.

## Outward Taylor recurrence and trace-matrix inertia {#sec.trace}

Measure the inward coordinate $y=1-x\in[0,1]$ on $[0,1]$ and $y=1+x\in[0,1]$ on $[-1,0]$. With signed slope $s=+t$ on the right half and $s=-t$ on the left half, the eigenvalue equation $-u''+tx\,u=E u$ reads $\frac{d^2 u}{dy^2}=(s-E-sy)u$. Starting from the Dirichlet initial data $(u(0),u'(0))=(0,1)$ (or $(1,0)$ for `N`), the Taylor expansion $u(y)=\sum_{n=0}^\infty a_n y^n$ satisfies the exact three-term outward recurrence
$$n(n-1)a_n=(s-E)a_{n-2}-s\,a_{n-3}\qquad(n\ge 2,\ a_{-1}=0). \tag{3}$$
Write $A_\pm(E)=u_\pm(1)=\sum_{n=0}^\infty a_n(\pm t)$ and $C_\pm(E)=u_\pm'(1)=\sum_{n=1}^\infty n\,a_n(\pm t)$ for the inward solutions $u_\pm(y)$ on $[0,1]$, so their physical pullbacks $\widetilde{u}_+(x)=u_+(1-x)$ on $(0,1]$ and $\widetilde{u}_-(x)=u_-(1+x)$ on $[-1,0)$ satisfy $\widetilde{u}_+(0^+)=A_+$, $\widetilde{u}_+'(0^+)=-C_+$, $\widetilde{u}_-(0^-)=A_-$, and $\widetilde{u}_-'(0^-)=C_-$. Eliminating scalar multiples $c_+,c_-$ from the $\delta'$ interface conditions (1) yields the entire characteristic function
$$F(E)=C_+(E)C_-(E)+\frac{C_+(E)A_-(E)+C_-(E)A_+(E)}{\beta}, \tag{4}$$
whose zeros are precisely the eigenvalues of $H_{\beta,tx}$.

```{=latex}
\begin{lemma}[Trace-matrix factorization and inertia]\label{lem:trace}
```

Fix $E\in\mathbb{R}$ and $\beta\neq 0$ (`D`), and suppose the inward solutions satisfy $u_+(y)>0$ and $u_-(y)>0$ on all of $(0,1]$, so that $A_+=A_+(E)>0$ and $A_-=A_-(E)>0$. Set $r=1/\beta$ and $p=C_+/A_++r$. Then for every real-valued $v\in\mathcal{D}_{\mathrm{D}}$,
$$\begin{aligned}
Q_{\beta,tx}[v]-E\|v\|^2 &= \int_{-1}^0 |v'-q_- v|^2\,dx+\int_0^1 |v'-q_+ v|^2\,dx \\
&\qquad +p\,v(0^+)^2-2r\,v(0^+)v(0^-)+\left(\frac{C_-}{A_-}+r\right)v(0^-)^2,
\end{aligned}$$
where $q_+(x)=\widetilde{u}_+'(x)/\widetilde{u}_+(x)=-u_+'(1-x)/u_+(1-x)$ on $(0,1)$ and $q_-(x)=\widetilde{u}_-'(x)/\widetilde{u}_-(x)=u_-'(1+x)/u_-(1+x)$ on $(-1,0)$. In particular:
1. If $p>0$ and $F(E)>0$, then $Q_{\beta,tx}[v]-E\|v\|^2>0$ for all nonzero real $v\in\mathcal{D}_{\mathrm{D}}$, so $\lambda_1(tx;\beta)>E$.
2. If $p>0$ and $F(E)<0$, then the quadratic form $Q_{\beta,tx}-E\|\cdot\|^2$ has Morse index $1$, so $\lambda_1(tx;\beta)<E<\lambda_2(tx;\beta)$.

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.trace
label: PROVED
-->

*Proof of Lemma \ref{lem:trace}.* Since $Q_{\beta,tx}$ and $H_{\beta,tx}$ are real, variational eigenvalues are determined on real-valued functions $v\in\mathcal{D}_{\mathrm{D}}$. On $(0,1)$, since $\widetilde{u}_+>0$ solves $-\widetilde{u}_+''+tx\,\widetilde{u}_+=E\widetilde{u}_+$ and $q_+=\widetilde{u}_+'/\widetilde{u}_+$ solves $q_+'=(tx-E)-q_+^2$, integrating by parts on $(0,1)$ with $v(1)=0$ and $\widetilde{u}_+(1)=u_+(0)=0$ (using Hardy's bound $|v(x)|^2/(1-x)\to 0$ as $x\to 1^-$) gives $\int_0^1(|v'|^2+(tx-E)|v|^2)\,dx=\int_0^1|v'-q_+ v|^2\,dx+(C_+/A_+)|v(0^+)|^2$. The symmetric identity on $(-1,0)$ contributes $\int_{-1}^0|v'|^2+(tx-E)|v|^2\,dx=\int_{-1}^0|v'-q_- v|^2\,dx+(C_-/A_-)|v(0^-)|^2$, and adding $r(v(0^+)-v(0^-))^2$ yields the stated decomposition.

Writing $x=v(0^+)$ and $y=v(0^-)$, the $2\times 2$ trace quadratic form $Q_{\mathrm{tr}}(x,y)=p x^2-2rxy+(C_-/A_-+r)y^2$ satisfies the Schur identity
$$p\,Q_{\mathrm{tr}}(x,y)=(px-ry)^2+\frac{F(E)}{A_+ A_-}\,y^2,$$
verified in `trace_matrix_pos` and `trace_matrix_neg_dir` in `lean/`. If $p>0$ and $F(E)>0$, then $Q_{\mathrm{tr}}(x,y)>0$ whenever $(x,y)\neq(0,0)$, while for $v\neq 0$ with $v(0^\pm)=0$ at least one of $v'-q_\pm v$ is nonzero (otherwise $v$ would be a multiple of $\widetilde{u}_\pm$ vanishing at $0^\pm$, contradicting $A_\pm>0$). Thus $\lambda_1>E$. If $p>0$ and $F(E)<0$, setting $(x,y)=(r,p)$ with $v=x\widetilde{u}_+/A_+$ on $(0,1)$ and $v=y\widetilde{u}_-/A_-$ on $(-1,0)$ makes the integrals vanish and gives $Q_{\mathrm{tr}}(r,p)=F(E)p/(A_+ A_-)<0$, so $\lambda_1<E$; conversely, restricting real $v\in\mathcal{D}_{\mathrm{D}}$ to the codimension-one subspace $v(0^-)=0$ ($y=0$) yields $Q_{\mathrm{tr}}(x,0)=px^2\ge 0$, and $Q_{\beta,tx}[v]-E\|v\|^2>0$ for every nonzero $v$ in this subspace (since equality forces $x=0$ via $p>0$ and $v'-q_\pm v=0$ on both halves, forcing $v\equiv 0$ by $A_\pm>0$). If $\lambda_2\le E$, some nonzero real linear combination of the first two eigenfunctions would satisfy $v(0^-)=0$ and $Q_{\beta,tx}[v]-E\|v\|^2\le 0$, a contradiction; hence $\lambda_2>E$. $\square$

## Exact degree-81 certificate at $t = 30$ {#sec.cert30}

We apply Lemma \ref{lem:trace} at $\beta=-13/20$, $t=30$, and $E\in\{-64/5,-10,-13/10\}$ using the truncated degree-81 sums $A_{\pm,81},C_{\pm,81}$.

```{=latex}
\begin{lemma}[Nodal positivity and Cauchy tail bounds]\label{lem:recurrence}
```

At $\beta=-13/20$, $t=30$, and $E\in\{-64/5,-10,-13/10\}$:
1. For $n\ge 82$, each block of three coefficients contracts by $\rho(E,s)=(|s-E|+|s|)/(82\cdot 81)<1/80$. Letting $M=\max(|a_{79}|,|a_{80}|,|a_{81}|)$, the truncation errors satisfy $|A-A_{81}|\le 3M/79$ and $|C-C_{81}|\le 4M$, with $M<2\cdot 10^{-35}$ in all six runs ($s=\pm 30$).
2. At $E=-64/5$ and $E=-10$, both inward solutions $u_+(y)$ and $u_-(y)$ are strictly positive on $(0,1]$.
3. With all Cauchy tail margins included, $\mathrm{diag}_1=C_+/A_++1/\beta>0$ at all three energies, $A_\pm>0$ at $E\in\{-64/5,-10\}$, and $F(-64/5)>0$, $F(-10)<0$, $F(-13/10)>0$.

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.recurrence
label: PROVED
certificate: results/check_exact.txt
-->

*Proof of Lemma \ref{lem:recurrence}.* By (3), $|a_n|\le\frac{|s-E|+|s|}{n(n-1)}\max(|a_{n-2}|,|a_{n-3}|)$. Since $\rho=(|s-E|+|s|)/(82\cdot 81)<1/80$ for $s=\pm 30$ and $E\in\{-64/5,-10,-13/10\}$, induction on three-term blocks $m\ge 1$ gives $|a_{79+3m}|,|a_{80+3m}|,|a_{81+3m}|\le M\cdot 80^{-m}$. Summing gives $|A-A_{81}|\le 3M\sum_{m=1}^\infty 80^{-m}=3M/79$ and $|C-C_{81}|\le M\sum_{m=1}^\infty(249+9(m-1))80^{-m}=(19680/6241)M<4M$.

For (2), on $(0,1]$ at $s=+30$, $s-E-sy=30(1-y)-E>0$ for $E\in\{-64/5,-10\}$, so $u_+''>0$ and $u_+(y)>0$ on $(0,1]$. On $(0,1]$ at $s=-30$, $-30(1-y)-E\ge -30-E\ge -20$ for all $E\le -10$ (including both $E=-10$ and $E=-64/5$). If $u_-$ vanished twice in $(0,1)$ at $0<y_1<y_2<1$, Dirichlet Poincaré on the consecutive nodal intervals $(0,y_1)$ and $(y_1,y_2)$ would give $(\pi/y_1)^2\le 20$ and $(\pi/(y_2-y_1))^2\le 20$, forcing $y_2\ge 2\pi/\sqrt{20}>1$, a contradiction. If $u_-$ vanished once in $(0,1)$, simplicity of zeros would force $u_-(1)=A_-<0$, contradicting the certified positivity $A_->0$ in (3).

The finite degree-81 exact rational evaluations of $A_{\pm,81},C_{\pm,81}$, tail moduli $M<2\cdot 10^{-35}$, contraction bounds $\rho<1/80$, positivity of $A_\pm$ and $\mathrm{diag}_1$ at $E\in\{-64/5,-10\}$, and finite determinant margins $F_{81}(-64/5)-m>0$, $F_{81}(-10)+m<0$, $F_{81}(-13/10)-m>0$ are formalised in `recurrence_F_signs` in `lean/DeltaPrimeGap.lean`; combining these margins with `evalF_tail_perturbation` and the analytical tail bounds above proves the infinite-series signs of $F(E)$, while $\mathrm{diag}_1(-13/10)>0$ is additionally verified in Table \ref{tab:t30}, `results/check_exact.txt`, and `results/c99_cert.txt`. $\square$

| $E$ | $A_+$ | $C_+$ | $A_-$ | $C_-$ | $F(E)$ | $\mathrm{diag}_1$ | $M_{\max}$ |
|:------:|------:|------:|------:|------:|--------:|------:|--------------:|
| $-64/5$ | $18.1304$ | $73.0439$ | $0.5930$ | $1.4831$ | $+0.3236$ | $2.490$ | $1.01\times 10^{-35}$ |
| $-10$ | $14.5295$ | $53.7290$ | $0.2850$ | $0.3504$ | $-12.5620$ | $2.159$ | $4.90\times 10^{-36}$ |
| $-13/10$ | $6.8099$ | $16.9120$ | $-0.1824$ | $-0.7017$ | $+0.2305$ | $0.945$ | $4.74\times 10^{-37}$ |

: Degree-81 outward rational evaluations at $\beta=-13/20$, $t=30$, `D` (6-digit display; exact rational bounds and zero-libm C99 binary64 intervals appear in `results/check_exact.txt` and `results/c99_cert.txt`).\label{tab:t30}

Combining Lemmas \ref{lem:trace} and \ref{lem:recurrence} proves $\lambda_1(30x;-13/20)\in(-64/5,-10)$ and $\lambda_2(30x;-13/20)>-10$, because $Q_{\beta,30x}-E\|\cdot\|^2$ is strictly positive at $E=-64/5$ and has Morse index $1$ at $E=-10$. Since $F(-10)<0$ and $F(-13/10)>0$ while $F$ is entire, the Intermediate Value Theorem gives a zero of $F$ in $(-10,-13/10)$, proving $\lambda_2(30x;-13/20)\in(-10,-13/10)$ and $\Gamma(V_{30};-13/20)<23/2=11.5$.

Across the entire amplitude range $t\in[0,60]$, numerical shooting confirms how this certified drop fits between the positive local curvature near $t=0$ and the asymptotic Airy regime for large $t$, as displayed in Figure \ref{fig:dip}.

![Non-monotone fundamental gap $\Gamma(V_t;-13/20)$ under Dirichlet outer boundary conditions. Left: $\Gamma(t)$ drops below $\Gamma(0)\approx 11.853$ and below the certified ceiling $23/2=11.5$ near $t=30$ before rising toward $c_{\mathrm{D}} t^{2/3}$. Right: zoom near $t=0$ showing the positive quadratic tangent $\frac{1}{2}\Gamma''(0)t^2$ ($\Gamma''(0)>0$) separating from the finite-tilt dip.\label{fig:dip}](figures/fig1_nonmonotone_dip.png){width=96%}

<!-- audio-description
Figure 1 has two panels. Left panel: fundamental gap Gamma(V_t; -13/20) versus tilt amplitude t from 0 to 60. The solid blue curve starts at Gamma(0) = 11.853 (horizontal dashed grey line), stays slightly above it up to t around 10.3, then dips below the horizontal dotted orange bound at 23/2 = 11.5, reaching an orange marker at t = 30 annotated certified dip < 11.5 (t=30, Gamma approx 11.266), before crossing back above 11.853 near t = 43.6 and climbing to 15.7 at t = 60. Right panel: zoom on t from 0 to 13 showing Gamma(t) - Gamma(0) (solid blue) rising gently to +0.0054 around t = 7 and turning negative past t = 10.3, while the dashed orange quadratic tangent (1/2) Gamma''(0) t^2 rises monotonically to +0.035.
-->

To finish Theorem \ref{thm:dip}, we certify the free ($t=0$) eigenvalues and local curvature $\Gamma''(0)$ at $\beta=-13/20$ using the exact Dalgarno-Lewis jet propagation developed in Section \ref{sec.jets}.

# Exact rational Dalgarno-Lewis jets {#sec.jets}

At $s=0$, the characteristic equation for the symmetric and antisymmetric perturbations of a simple free eigenvalue $E_0$ under $V(x)=sx$ reduces cleanly to a single algebraic equation. Recall $U(E,s)=A(E,s)+\frac{\beta}{2}C(E,s)$, where $A(E,s),C(E,s)$ are the outward solution values at $x=0^+$ for signed slope $s$. Since $A_-(E,s)=A(E,-s)$ and $C_-(E,s)=C(E,-s)$, (4) factors at $s=0$ into $U(E_0,0)\,C(E_0,0)=0$, where $U(E_0,0)=0$ gives odd free levels and $C(E_0,0)=0$ gives even free levels. Expanding $F(E_0+\varepsilon,s)$ in $s$ and $\varepsilon$ around $(E_0,0)$ via $U(E,s)=U_0+U_1 s+U_2 s^2+U_e\varepsilon+\dots$ and $C(E,s)=C_0+C_1 s+C_2 s^2+C_e\varepsilon+\dots$ (with $U_\pm=U_0\pm U_1 s+U_2 s^2+U_e\varepsilon$ and $C_\pm=C_0\pm C_1 s+C_2 s^2+C_e\varepsilon$), the coefficient of $s^2$ in $\beta F=U_+ C_-+U_- C_+$ cancels $s^1$ by parity and gives
$$E''(0)=-2\,\frac{U_2 C_0+U_0 C_2-U_1 C_1}{U_e C_0+U_0 C_e}. \tag{5}$$
In terms of the Taylor coefficients $u(y;s,\varepsilon)=\sum_{n=0}^\infty(a_{n,0}+a_{n,1}s+a_{n,2}s^2+a_{n,e}\varepsilon)y^n$, the outward recurrence (3) propagates the jet exactly by
$$\begin{aligned}
n(n-1)a_{n,0} &= -E_0 a_{n-2,0}, \\
n(n-1)a_{n,1} &= -E_0 a_{n-2,1}+a_{n-2,0}-a_{n-3,0}, \\
n(n-1)a_{n,2} &= -E_0 a_{n-2,2}+a_{n-2,1}-a_{n-3,1}, \\
n(n-1)a_{n,e} &= -E_0 a_{n-2,e}-a_{n-2,0}.
\end{aligned} \tag{6}$$
On the complex polydisk $|s|\le 1$, $|\varepsilon|\le 1$, the majorant $|a_n(s,\varepsilon)|\le \tilde{a}_n$ obeys $n(n-1)\tilde{a}_n=(|E_0|+2)\tilde{a}_{n-2}+\tilde{a}_{n-3}$ with $(\tilde{a}_0,\tilde{a}_1)=(0,1)$ (`D`) or $(1,0)$ (`N`), so by Cauchy's estimates every jet coefficient $a_{n,k}$ satisfies $|a_{n,k}|\le \tilde{a}_n$. Truncating at $N=81$ gives $\max(\tilde{a}_{79},\tilde{a}_{80},\tilde{a}_{81})<4.1\times 10^{-62}$ across all $|E_0|\le 17$ (specifically $\le 7.5\times 10^{-68}$ at $(\mathrm{D},-13/20)$, $\le 2.3\times 10^{-63}$ at $(\mathrm{D},-1/2)$, and $\le 1.04\times 10^{-62}$ at $(\mathrm{N},-1/2)$), bounding every jet truncation error below $2\times 10^{-61}$.

For the Neumann even state $\lambda_2(0)=0$ (`N` with $\beta<0$), the ODE calculation (5) is closed-form: the first-order perturbation $w$ solving $-w''=-x$ on $(0,1)$ with $w'(1)=0$ and $w(0)=\frac{\beta}{2}w'(0)$ is $w(x)=x^3/6-x/2-\beta/4$, yielding
$$\lambda_2''(0)=2\int_0^1 x\,w(x)\,dx=-\frac{4}{15}-\frac{\beta}{4}\qquad(\text{Neumann, even }E_0=0,\ \beta<0), \tag{7}$$
which evaluates to $-17/120$ at $\beta=-1/2$.

*Proof of Theorems \ref{thm:dip} and \ref{thm:witnesses}.* At $s=0$ and $\beta<0$, Proposition \ref{prop:domain}(3) gives $\mu_1^{\mathrm{R}}(2/\beta;0)<\mu_1^{\mathrm{D}}(0)<\mu_2^{\mathrm{R}}(2/\beta;0)$ (where $\mu_1^{\mathrm{D}}(0)=\pi^2$ in `D` and $\pi^2/4$ in `N`), so at most one eigenvalue can lie below $0$. Explicitly, $f_{\mathrm{D}}(\kappa)=\kappa\coth\kappa$ has derivative $(\sinh\kappa\cosh\kappa-\kappa)/\sinh^2\kappa>0$ on $(0,\infty)$ with $f_{\mathrm{D}}(0^+)=1$, and $f_{\mathrm{N}}(\kappa)=\kappa\tanh\kappa$ has derivative $\tanh\kappa+\kappa\,\mathrm{sech}^2\kappa>0$ on $(0,\infty)$ with $f_{\mathrm{N}}(0^+)=0$, with $f_{\mathrm{D}}(\kappa),f_{\mathrm{N}}(\kappa)\to+\infty$ as $\kappa\to\infty$, guaranteeing a unique negative odd eigenvalue $E_1<0$ (`-2<\beta<0` in `D`, all `\beta<0` in `N`), while $\mu_1^{\mathrm{N}}(0)=\pi^2/4\in(2.46740110,2.46740111)$ (`D`) or $0$ (`N`) is the even ground level. Evaluating (3) at $N=81$ over the rational endpoints in Table \ref{tab:jets} verifies opposite signs of $U_0$ and $C_0$, trapping both $\lambda_1(0)$ and $\lambda_2(0)$ inside those width-$10^{-8}$ brackets. Propagating the **entire rational bracket interval** $[E_{\mathrm{lo}},E_{\mathrm{hi}}]$ of width $10^{-8}$ through (6) with Cauchy tail margins yields rigorous rational and zero-libm binary64 enclosures for $E_1''(0)$, $E_2''(0)$, and $\Gamma''(0)=E_2''(0)-E_1''(0)$ (the conditional cross-multiplication quotient step is formalised in `jet_curvature_cmp` in `lean/DeltaPrimeGap.lean`, and the concrete bracket evaluations appear in `code/check_exact.py` and `code/delta_prime_cert.c`). At $(\mathrm{D},-13/20)$, $\Gamma(0)>2.46740110-(-9.38514402)>11.85$ and $\Gamma''(0)\in(0.00041401,0.00041403)>0$, completing Theorem \ref{thm:dip}. At $(\mathrm{D},-1/2)$ and $(\mathrm{N},-1/2)$, $\Gamma''(0)$ lies strictly below zero as recorded in Table \ref{tab:jets}, proving Theorem \ref{thm:witnesses}. $\square$

| Case | $\lambda_1(0)$ | $\lambda_2(0)$ | $\Gamma''(0)$ |
|:-------------|:----------------------------|:------------------------|:----------------------------|
| `D`, $-13/20$ | $(-9.38514403,$ $-9.38514402)$ | $(2.46740110,$ $2.46740111)$ | $(+0.00041401,$ $+0.00041403)$ |
| `D`, $-1/2$ | $(-15.97842882,$ $-15.97842881)$ | $(2.46740110,$ $2.46740111)$ | $(-0.01001365,$ $-0.01001363)$ |
| `N`, $-1/2$ | $(-16.02136952,$ $-16.02136951)$ | $0$ (exact) | $(-0.13790664,$ $-0.13790663)$ |

: Certified free eigenvalue brackets and interval Dalgarno-Lewis gap curvatures $\Gamma''(0)$ (Theorems \ref{thm:dip} and \ref{thm:witnesses}).\label{tab:jets}

Figure \ref{fig:curv_airy} displays the variation of $\Gamma''(0)$ across negative $\beta$ together with the large-tilt convergence $\Gamma(V_t;\beta)/t^{2/3}\to c_{\mathrm{BC}}$ proved in Theorem \ref{thm:airy}.

![Left: local gap curvature $\Gamma''(0)$ versus $\beta$ for Dirichlet and Neumann outer boundary conditions, with certified markers at $\beta=-13/20$ and $\beta=-1/2$. Right: large-tilt convergence $\Gamma(V_t;\beta)/t^{2/3}\to c_{\mathrm{BC}}$ for both boundary conditions and both signs of $\beta$.\label{fig:curv_airy}](figures/fig2_local_curvature_and_airy.png){width=96%}

<!-- audio-description
Figure 2 has two panels. Left panel: local curvature Gamma''(0) versus coupling beta from -1.20 to -0.35. The solid blue Dirichlet curve crosses zero smoothly from positive to negative around beta = -0.644, passing through the blue dot at beta = -13/20 (Gamma'' > 0) and a blue square at beta = -1/2 (negative). The dashed orange Neumann curve crosses zero near beta = -0.904 and drops steeply through an orange square at beta = -1/2 (Gamma'' = -0.1379). Right panel: log-scale tilt amplitude t from 20 to 5120 on the horizontal axis versus Gamma(V_t; beta) / t^(2/3) on the vertical axis. Both Dirichlet curves (beta = -13/20 solid blue circles, beta = +1 dashed green) converge cleanly to the dotted horizontal limit a_2 - a_1 approx 1.750 by t = 320; both Neumann curves (beta = -13/20 solid orange squares, beta = +1 dash-dot grey) converge to a'_2 - a'_1 approx 2.229.
-->

Both curves in Figure \ref{fig:curv_airy} illustrate the two complementary mechanisms established in Theorems \ref{thm:airy}--\ref{thm:witnesses}: near $t=0$, the negative coupling drags the antisymmetric mode into the interface enough to invert $\Gamma''(0)$ cleanly below zero around $\beta\approx -0.644$ (`D`) and $\beta\approx -0.904$ (`N`), whereas as $t$ grows the scaled ratio $\Gamma(V_t;\beta)/t^{2/3}$ converges toward $c_{\mathrm{BC}}$ across all four tested combinations of coupling sign and boundary condition.

# Formal verification and numerical checks {#sec.checks}

The directory `lean/` contains a standalone Lean 4 project built against Mathlib v4.36.0 (`results/lean_build.txt`). The implementation module `lean/DeltaPrimeGap.lean` and verification script `lean/AxiomsCheck.lean` build with zero `sorry`, zero `native_decide`, `leanchecker` exit code `0`, and standard axioms `[propext, Classical.choice, Quot.sound]` across all six theorems, whose signatures match the separate specification-only template `lean/Challenge.lean` (which holds six specification `sorry` placeholders for signature auditing):

- `trace_matrix_pos` and `trace_matrix_neg_dir` (Lemma \ref{lem:trace}, Schur complement positivity and existence of the negative trace direction);
- `even_convex_half_nondec` (Theorem \ref{thm:even_convex}, monotonicity of continuous even convex potentials on $[0,1]$);
- `jet_curvature_cmp` (Theorems \ref{thm:dip} and \ref{thm:witnesses}, conditional rational quotient inequality assuming numerator/denominator cross-multiplication bounds);
- `evalF_tail_perturbation` and `recurrence_F_signs` (Lemma \ref{lem:recurrence}, algebraic perturbation bound and finite degree-81 exact rational outward recurrence with contraction/tail bounds, positivity of $A_\pm$ and $\mathrm{diag}_1$ at $E\in\{-64/5,-10\}$, and finite determinant margins $F_{81}\mp m$ at $E\in\{-64/5,-10,-13/10\}$, $\beta=-13/20$, $s=\pm 30$).

The analytical spectral-theory steps (domain self-adjointness, Robin homotopy, Airy asymptotics, Morse-index upper bound in Lemma \ref{lem:trace}, ODE series identification, and concrete rational jet enclosures) are proved in prose in Sections \ref{sec.domain}--\ref{sec.jets} and cross-checked in Python and C99.

The directory `code/` provides two independent verification pipelines: a zero-libm IEEE-754 binary64 outward-rounded interval certifier (`code/delta_prime_cert.c`, `code/verify_c99.sh`, compiled with `-std=c99`, `-Wall`, `-Wextra`, `-Werror`, `-ffp-contract=off`, `-mno-fma`, and `-fno-builtin`, verified with zero `libm.so` linkage, `FMA=0`, byte-identical SHA-256 across `-O0`, `-O2`, and `-O2` with `-fsanitize=undefined,address`, plus `--selftest` rejecting four sabotaged mutants) and pure-Python exact `fractions.Fraction` and 50-digit `mpmath` cross-checks (`code/check_exact.py`, `code/check_asymptotics.py`).

# Concluding remarks {#sec.concluding}

For one-dimensional Schrödinger operators with a $\delta'$-interface, parity symmetry preserves the even-convex gap comparison unconditionally across all nonzero couplings, and large affine tilts restore Airy-scale gap growth at rate $t^{2/3}$. Nevertheless, the local second-derivative criterion at zero tilt fails as a global Dirichlet safety boundary: positive curvature at $\beta=-13/20$ coexists with a certified finite-tilt gap loss below $\Gamma(0;-13/20)$ at $t=30$. Determining the full class of non-symmetric convex potentials for which $\Gamma(V;\beta)\ge\Gamma(0;\beta)$ holds globally for $\beta>0$ or for negative couplings below $-13/20$, as well as proving uniqueness of the local curvature sign changes in $\beta$, lies outside the scope of this work.

# Code and data {#sec.code}

This archive contains the Lean 4 formalization in `lean/`, the C99 and Python verification scripts in `code/`, archived outputs in `results/`, publication figures in `figures/`, and a plain-language companion introduction in `intro/`. The Python scripts require Python 3 with NumPy, SymPy, mpmath, and Matplotlib. `make check` runs the Python suite, `make c99` runs the zero-libm C99 certifier, `make figures` redraws the figures, and `make lean` builds the Lean project and runs `AxiomsCheck.lean` (`leanchecker DeltaPrimeGap` can also be run directly where installed).

The code and data are archived at https://github.com/mik-tf/delta-prime-schrodinger-local-vs-finite-tilt-gap (DOI: 10.5281/zenodo.25822599).

# Acknowledgements {#sec.ack .unnumbered}

We are grateful to Mark S. Ashbaugh and Rafael D. Benguria, whose symmetric single-well comparison in *Optimal lower bound for the gap between the first two eigenvalues of one-dimensional Schrödinger operators with symmetric single-well potentials*, Proc. Amer. Math. Soc. **105** (1989) [AB89], is the starting point of the even-potential comparison proved here.

# Use of AI {#sec.ai .unnumbered}

ChatGPT (OpenAI), Claude (Anthropic), Gemini (Google), Grok (xAI) and Qwen (Alibaba) were used in December 2026, under the author's direction, for exploratory computation, derivations, code, checks, literature search and drafting.

# References {#sec.refs .unnumbered}

- **[AB89]** M. S. Ashbaugh, R. D. Benguria, *Optimal lower bound for the gap between the first two eigenvalues of one-dimensional Schrödinger operators with symmetric single-well potentials*, Proc. Amer. Math. Soc. **105** (1989), no. 2, 419-424, doi:10.1090/S0002-9939-1989-0942630-X.
- **[AC11]** B. Andrews, J. Clutterbuck, *Proof of the fundamental gap conjecture*, J. Amer. Math. Soc. **24** (2011), no. 3, 899-916, doi:10.1090/S0894-0347-2011-00699-1, arXiv:1006.1686.
- **[AGHH05]** S. Albeverio, F. Gesztesy, R. Høegh-Krohn, H. Holden, *Solvable Models in Quantum Mechanics*, 2nd ed., AMS Chelsea Publishing, Providence, RI, 2005, doi:10.1090/chel/350.
- **[BEKS94]** J. F. Brasche, P. Exner, Yu. A. Kuperin, P. Šeba, *Schrödinger operators with singular interactions*, J. Math. Anal. Appl. **184** (1994), no. 1, 112-139, doi:10.1006/jmaa.1994.1188.
- **[EP09]** P. Exner, O. Post, *Approximation of quantum graph vertex couplings by scaled Schrödinger operators on thin branched manifolds*, J. Phys. A **42** (2009), no. 41, 415305, doi:10.1088/1751-8113/42/41/415305, arXiv:0811.3707.
- **[Kat95]** T. Kato, *Perturbation Theory for Linear Operators*, Springer-Verlag, Berlin, 1995, doi:10.1007/978-3-642-66282-9.
- **[Kur96]** P. Kurasov, *Distribution theory for discontinuous test functions and differential operators with generalized coefficients*, J. Math. Anal. Appl. **201** (1996), no. 1, 297-323, doi:10.1006/jmaa.1996.0256.
- **[Lav94]** R. Lavine, *The eigenvalue gap for one-dimensional convex potentials*, Proc. Amer. Math. Soc. **121** (1994), no. 3, 815-821, doi:10.1090/S0002-9939-1994-1185270-4.
