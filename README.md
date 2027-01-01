# Mode transfer and entry–exit laws for coupled slow–fast systems with spectral crossings

[![Lean formal verification](https://github.com/h-lu/mode-transfer-entry-exit-laws/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/h-lu/mode-transfer-entry-exit-laws/actions/runs/52917340614)

**Formalization scope:** 30 selected statements in 19 groups passed the official verification, including the exact scope enumerated in the [paper-to-statement map](formalization/STATEMENT-MAP.tsv).

**Haibo Lu · Shanghai Institute of Technology**
27 December 2026

[**Read the article (77 pages)**](reproduction/paper/first-return.pdf) · [Complete scientific reproducibility archive](artifacts/first-return.zip) · [Expanded LaTeX](reading/reading-copy.tex) · [Reading package](artifacts/reading.zip) · [Release checksums](RELEASE.sha256) · [Zenodo (DOI)](https://doi.org/10.5281/zenodo.25675370) · [Hexagon 2612.09038v1](https://hexagonmath.org/2612.09038v1)

## Research problem

In a slow–fast dynamical system, attraction can accumulate long before instability becomes visible. If the fast linearization changes its leading direction, however, the accumulated spectral growth alone may not determine when a trajectory exits: the incident vector must actually reach the outgoing expanding direction. Different signed transport paths can reinforce or cancel one another. The central question is how to determine the first return to a prescribed fast radius in a genuinely coupled high-dimensional system.

The higher-dimensional extension was explicitly raised by Kaklamanos, Kuehn, Popović and Sensi in [*Entry-exit functions in fast-slow systems with intersecting eigenvalues*, JDDE 37 (2025), 559–576, §4](https://doi.org/10.1007/s10884-023-10266-2). Their two-fast-variable problem is a starting point, not a general multidimensional transfer theory. Scalar entry–exit balance was already established in earlier work, and later special cases include fixed nilpotent or independent blocks ([Borsotti, arXiv:2610.15670](https://arxiv.org/abs/2610.15670)) and nonnegative network feeding ([Beldiman and Halanay, arXiv:2611.21420](https://arxiv.org/abs/2611.21420)). These mechanisms do not by themselves determine signed cancellation in a coupled initial-value problem. The precise assumptions and comparison with these works are documented in the [literature notes](reproduction/records/LITERATURE.md).

## Main mathematical results

### 1. General coupled entry–exit theorem (Theorem 2.5)

Consider a smooth slow–fast system with fixed finite fast dimension $n\geq 1$ and any fixed finite number $d\geq 0$ of additional slow coordinates:

$$
\dot x=\varepsilon g,\qquad \dot z=\varepsilon H,\qquad \dot y=Q,\qquad g\gt 0,\quad Q(x,z,0,\varepsilon)=0 .
$$

Straighten the reduced slow orbit and use $x$ as the independent variable. Let $F=Q/g$, $A_0(x)=D_y F(x,w_0,0,0)$, and define

$$
\lambda(x)=\max_{\mu\in\mathrm{spec} A_0(x)}\mathrm{Re} \mu,\qquad S(x)=\int_a^x\lambda(t) dt.
$$

Starting at $(a,w_0,\delta\theta)$ with $\lVert\theta\rVert=1$, seek the **first return to the full Euclidean fast radius** $\Verty\Vert=\delta$ after strict initial decrease. Fix the entrance and sections, then sufficiently small fixed $\delta$, then take sufficiently small $\varepsilon\gt 0$.

The entrance $a$ and terminal interval $[u,v]$ are regular (simple real leading eigenvalue with strictly larger real part than all others); $a\lt u\lt b\lt v$, $\lambda(a)\lt 0$, $S\lt 0$ on $(a,b)$, $S(b)=0$, and $\lambda\gt 0$ on $[u,v]$. Initial transient contraction is required. For the cancellation test assume a smooth secondary bound $\nu\lt \lambda$, above every other spectral real part on $[u,v]$, with

$$
\max_{u\leq x\leq v}\left(S(u)+\int_u^x\nu(t) dt\right)\lt 0.
$$

Finitely many fixed interior crossing intervals $I_j=[s_j,t_j]\subset(a,u)$ have regular endpoints and complement; multiplicities *inside* them are unrestricted. Write $U_\varepsilon$ for the effective linear propagator (including the entry displacement), $r,\ell$ for normalized right/left leading eigenvectors, and $S^{\ast}$ for the permitted accumulated rate, with $\lambda_\varepsilon^{\ast}=\lambda$ off the crossings and $\lVert\lambda_\varepsilon^{\ast}-\lambda\rVert_{L^1}=o(1)$.

**Signed mode transfer.** With normalized propagator $V^{\ast}(x,t)=e^{-(S^{\ast}(x)-S^{\ast}(t))/\varepsilon}U_\varepsilon(x,t)$ and regular transport rate $c=\ell A_1r-\ell r'$, the crossing factors and transmitted amplitude are

$$
D_j=\ell(t_j)V^{\ast}(t_j,s_j)r(s_j),\qquad
K_\varepsilon(u)=E_a\exp\left(\int_{[a,u]\setminus\bigcup_j I_j}c\right)\prod_j D_j.
$$

Here $E_a$ is the incident coefficient determined by the incoming frozen orbit. If $E_a\ne0$, the normalized incoming vector satisfies

$$
e^{-S^{\ast}(u)/\varepsilon}y(u)=K_\varepsilon(u)\big(r(u)+O(\varepsilon)\big)+O(e^{-\xi/\varepsilon}),\quad \xi\gt 0.
$$

All modes inside a crossing contribute to $D_j$. A small or zero factor does not in itself establish exact nonreturn.

**Exact cancellation and the first hit.** Subtract the small mixed-boundary solution $y^\circ$ with the same complementary data at $u$ and zero leading projection at $v$. With $\mathcal C(x)=\exp(\int_u^x c(t) dt)$, set

$$
\mathcal A_\varepsilon=e^{-S^{\ast}(u)/\varepsilon}\ell(u)\big(y(u)-y^\circ(u)\big),\qquad
\mathcal D_\varepsilon=-\varepsilon\log|\mathcal A_\varepsilon|.
$$

The theorem proves $\mathcal A_\varepsilon=K_\varepsilon(u)(1+O(\varepsilon))+O(e^{-\xi/\varepsilon})$ when $E_a\ne 0$. For any permitted entrance, **if $\mathcal A_\varepsilon=0$ there is no return through $v$**. Otherwise, for fixed $b\lt h_0\lt v$ and $\mathcal D_\varepsilon\le S^{\ast}(h_0)$, the matching point $p$ is the unique root

$$
\boxed{S^{\ast}(p)=-\varepsilon\log|\mathcal A_\varepsilon\mathcal C(p)|.}
$$

Let $Y_p$ be the signed frozen outgoing orbit and $\tau_p$ its first hit of the radius $\delta$. Then

$$
\boxed{x_{\mathrm{ex}}=p+\varepsilon\tau_p+O(\varepsilon^2),\qquad y_{\mathrm{ex}}=Y_p(\tau_p)+O(\varepsilon).}
$$

The additional slow displacement is $w_{\mathrm{ex}}=w_0+\varepsilon(w_1+w_p)+O(\varepsilon^2)$. With the entry and exit corrections defined in the paper, the **physical elapsed time** is

$$
T_{\mathrm{ex}}=\frac{1}{\varepsilon}\int_a^p k_0(x) dx+k_0(p)\tau_p+\int_a^p k_1(x) dx+J_a+J_p+O(\varepsilon).
$$

If $\mathcal D_\varepsilon\gt S^{\ast}(h_0)$, return is excluded through every fixed $h_1\lt h_0$ in the terminal interval, not necessarily through $v$. When $E_a\ne0$ and $\varepsilon\log|K_\varepsilon(b)|=o(1)$, the product itself can replace the exact amplitude in the first-hit law and $p\to b$. In the linear case with $S^{\ast}=S$ and $K_\varepsilon(b)=\delta\varepsilon^\beta(C+o(1))$, $C\ne0$, this gives the explicit correction

$$
x_{\mathrm{ex}}=b+\frac{\varepsilon}{\lambda(b)}\big(\beta\log(1/\varepsilon)-\log|C|\big)+o(\varepsilon).
$$

Thus even a fixed leading spectral rate does not determine the return: the transmitted amplitude controls a logarithmic correction, delay, advance, or actual nonreturn.

[View the signed-path schematic (Figure 1, vector PDF)](reproduction/paper/figures/passage.pdf).

### 2. Sharp ordered transfer at merging crossings (Theorem 4.3)

For a bounded frame of blocks with real rates $\lambda_i$ and bounded rotations/couplings, assume a uniform $C^{r+1}$ bound and finite-order gap condition for an integer $r\ge1$:

$$
\max_{0\leq k\leq r}|(\lambda_i-\lambda_j)^{(k)}(x)|\ge c\gt 0\qquad(i\ne j).
$$

There is **no minimum spacing assumption** between the zeros. Write $V=\sum_{j=0}^N M_j+R_N$ for the ordered-integral expansion, where $M_j$ sums paths with $j$ changes, $H=\varepsilon^{1/(r+1)}$, and $L_1=\log(1/\varepsilon)$, $L_r=1$ for $r\gt 1$. Uniformly on subintervals,

$$
\VertM_j\Vert\le C^{j+1}H^j L_r^{\lfloor j/2\rfloor},\qquad
\VertR_N\Vert\le 2 C^{N+2}H^{N+1}L_r^{\lfloor(N+1)/2\rfloor}.
$$

Both orders are sharp for each fixed index. Corollary 4.5 gives a coupled three-mode example in which competing signed paths yield a continuum of limiting first-hit positions, or exact nonreturn at a specified section.

### 3. Merging defective groups and Jordan chains (Theorem 6.5, Corollary 6.6)

For graded merging Jordan groups of maximum chain length $k\ge3$ satisfying Definition 6.1 and scaling (6.4), use $x=c+\alpha t$, $\eta=\varepsilon/\alpha^2$ with $\eta$ tending to zero at least as a power of $\varepsilon$. For every fixed $K\gt 0$, a transfer calculation with $\lceil C_K/\eta\rceil$ exact ordered integrations gives

$$
V^{\ast}(v,u)=\alpha^{k-1}\left\lbrace B_\varepsilon C_\varepsilon\big(T_{\ast}+O(\eta)\big)+O(e^{-K/\eta})\right\rbrace .
$$

Here $|B_\varepsilon|$ is bounded above and away from zero, and $C_\varepsilon$ is polynomially bounded in $1/\varepsilon$. Define the signed projection $D_\varepsilon^{\ast}$ and loss $\mathfrak d_\varepsilon=-\eta\log|\alpha^{1-k}D_\varepsilon^{\ast}|$. The clipped loss is determined to order $\eta$; under the uniform terminal return hypotheses, finite entrance order and bounded loss,

$$
\boxed{x_{\mathrm{ex}}=b_\xi+\frac{\alpha^2}{\lambda_\xi(b_\xi)}\big(\mathfrak d_\varepsilon-\mathcal J_{\varepsilon,\xi}\big)+o(\alpha^2).}
$$

The action correction $\mathcal J_{\varepsilon,\xi}$ competes with the logarithmic loss on the same scale. Diverging loss excludes return through $b_\xi+C\alpha^2$ for each fixed $C$. Further results identify oscillatory interference for specified complex oscillator systems (Theorem 5.2) and signed graded chains (Theorem 7.3 and following corollaries), not arbitrary interacting complex blocks.

### 4. Multiple zeros and nonlinear late-contact thresholds (Theorems 8.2, 9.4)

On a regular terminal interval, suppose $S(X(t))=\alpha t^n$, where $n\ge2$ is the contact order and $(-1)^n\alpha\lt 0$. For the linear problem under the stated entrance/height conditions, the exact radius logarithm is

$$
f(t)=\alpha t^n+\varepsilon(H+g(t)),\qquad H=\log d_\varepsilon,\quad g(0)=0.
$$

Here $d_\varepsilon$ is the normalized height at the balance point. There are at most $n$ real contacts in the fixed contact interval, with multiplicity. Odd order gives a local hit; even order gives a hit **if and only if**

$$
H\ge H_{\ast}=-\max_{|t|\leq T_0}\left\lbrace \frac{\alpha t^n}{\varepsilon}+g(t)\right\rbrace .
$$

The exact derivative partition gives a first-zero approximation whose error is at most $C\varepsilon$ times the distance to the nearer cell endpoint, even when the cell shrinks.

For even contact in the specified nonlinear normal form of Theorem 9.2(2), with positive oriented nonlinear coefficient, the unstable nonzero equilibrium branch has eigenvalue $\Lambda_{\ast}(x)\gt 0$. Define $I(t)=\int_b^{X(t)}\Lambda_{\ast}(x) dx$. If the entrance height is $d=d_{T_0}(1+\Delta)$, where $d_{T_0}$ is the exact endpoint threshold, and $\Delta\downarrow0$, $-\varepsilon\log\Delta\to h_{\ast}\in[0,\infty]$, then Theorem 9.4 proves

$$
\boxed{t_{\mathrm{ex}}\longrightarrow I^{-1}\big(\min\lbrace h_{\ast},I(T_0)\rbrace \big).}
$$

At $\Delta=0$ the first hit is the endpoint; at $\Delta\lt 0$ within the stated range there is no hit through it. Thus exponentially small height differences can correspond to macroscopically different delays.

**Scope:** These results retain the specified regular endpoint, gap, scale, entrance and normal-form assumptions. They do not establish a general classification of jointly interacting complex blocks, crossings entering endpoint layers, or late-contact evolution with additional slow coordinates. See [precise theorem hypotheses and other results](reproduction/records/ACCEPTANCE.md).

## Figures and proof structure

The first two figures explain the mechanism and the proof: a change of leading mode with signed transfer paths, and the mixed boundary construction, matching point and frozen outgoing first hit. [Figure 1](reproduction/paper/figures/passage.pdf) and [Figure 2](reproduction/paper/figures/matching.pdf) are schematics with editable TikZ sources; the three remaining figures are computed comparisons. The article distinguishes illustrations, exact finite arithmetic enclosures and floating-point comparisons.

## Reproducibility

The complete frozen scientific archive contains the manuscript, modular LaTeX, figures, scripts, numerical data, finite arithmetic records and checksums. [Reproduction instructions](reproduction/README.md) distinguish bounded checks of the supplied evidence and a full optional numerical regeneration. The supplied archive is preserved unchanged.

```bash
sha256sum -c RELEASE.sha256
cd reproduction
make verify
make evidence
make paper
make check
```

The bounded evidence checks do not repeat long numerical integrations. The exact recurrence and integer-grid records, assumptions of the finite enclosures, and separate floating-point comparisons are documented in [Verification](reproduction/records/VERIFICATION.md) and the [replication guide](reproduction/replication/README.md). To regenerate the figures or perform full replay, follow those instructions in a separate working copy.

## Citation and use of AI

Haibo Lu. *Mode transfer and entry–exit laws for coupled slow–fast systems with spectral crossings*. 27 December 2026.

**Use of AI.** OpenAI Codex (GPT-6.3 Astra) was used extensively to assist in developing and checking mathematical arguments, searching the literature, preparing and revising the manuscript, and preparing and running reproducible computational materials. The mathematical conclusions are based on the arguments presented in the paper. The author takes responsibility for the manuscript.

## License

The manuscript and its LaTeX source are distributed under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/). See [PAPER-LICENSE.md](PAPER-LICENSE.md) for scope and attribution.

## Lean formalization

[Lean source and reproducibility instructions](formalization/README.md) · [30-statement correspondence](formalization/STATEMENT-MAP.tsv) · [Official verification CI](https://github.com/h-lu/mode-transfer-entry-exit-laws/actions/workflows/lean.yml)

All 30 selected statements passed exact local type comparison and proof-side LeanChecker replay. The [successful hosted independent verification](https://github.com/h-lu/mode-transfer-entry-exit-laws/actions/runs/52917340614) covers all 30 selected statements in 19 comparator groups at its exact verified commit; this supersedes the older definition-comparison failures. The [statement map](formalization/STATEMENT-MAP.tsv) identifies each selected result and its scope. This is not a registry acceptance. The original mathematical article is unchanged.

Original Lean code: [Apache-2.0](LICENSE); paper and manuscript: [CC BY 4.0](PAPER-LICENSE.md).
