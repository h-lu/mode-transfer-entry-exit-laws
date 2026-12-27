# Mode transfer and entry–exit laws for coupled slow–fast systems with spectral crossings

**Haibo Lu · Shanghai Institute of Technology**
27 December 2026

[**Read the article (77 pages)**](reproduction/paper/first-return.pdf) · [Complete scientific reproducibility archive](artifacts/first-return.zip) · [Expanded LaTeX](reading/reading-copy.tex) · [Reading package](artifacts/reading.zip) · [Release checksums](RELEASE.sha256)

## Research problem

In a slow–fast dynamical system, attraction can accumulate long before instability becomes visible. If the fast linearization changes its leading direction, however, the accumulated spectral growth alone may not determine when a trajectory exits: the incident vector must actually reach the outgoing expanding direction. Different signed transport paths can reinforce or cancel one another. The central question is how to determine the first return to a prescribed fast radius in a genuinely coupled high-dimensional system.

The higher-dimensional extension was explicitly raised by Kaklamanos, Kuehn, Popović and Sensi in [*Entry-exit functions in fast-slow systems with intersecting eigenvalues*, JDDE 37 (2025), 559–576, §4](https://doi.org/10.1007/s10884-023-10266-2). Their two-fast-variable problem is a starting point, not a general multidimensional transfer theory. Scalar entry–exit balance was already established in earlier work, and later special cases include fixed nilpotent or independent blocks ([Borsotti, arXiv:2610.15670](https://arxiv.org/abs/2610.15670)) and nonnegative network feeding ([Beldiman and Halanay, arXiv:2611.21420](https://arxiv.org/abs/2611.21420)). These mechanisms do not by themselves determine signed cancellation in a coupled initial-value problem. The precise assumptions and comparison with these works are documented in the [literature notes](reproduction/records/LITERATURE.md).

## Main contributions

### 1. Coupled transfer and a nonlinear first-return law — Theorem 2.5

The setting is a smooth slow–fast system with fixed finite fast dimension n ≥ 1 and any fixed finite number of additional slow coordinates. The zero fast state is invariant and the primary slow variable has positive speed. Starting at a prescribed incoming vector of norm δ, the first hit is the first return to the **full Euclidean fast radius δ** after strict initial decrease.

The theorem combines transport through finitely many interior crossing intervals; eigenvalue multiplicities inside these intervals are unrestricted. Regular entrance and terminal portions have a simple real leading eigenvalue with strict spectral gap. The assumptions also include an attracting entrance in the tested direction, a negative accumulated growth before its first zero, positive terminal leading rate, and a strict bound on secondary growth for the cancellation calculation. Sections and data are fixed first, then sufficiently small δ, then sufficiently small ε; parameter-family versions require the explicit uniform hypotheses.

* A product of signed transfer factors gives the leading transmitted amplitude under its quantitative nonvanishing condition, including relative order-ε and exponentially small absolute error.
* When that product becomes too small, a mixed boundary problem gives the exact signed residual amplitude. A vanishing factor is not the same as an exactly zero residual. An exact residual zero excludes return through the specified terminal section.
* When the matching condition holds, the first-return law gives order-ε² errors in the return position and straightened slow displacement, and order-ε errors in the fast state and physical elapsed time. Large loss instead excludes a hit through each fixed section in the indicated shorter interval.

This distinguishes a growth-balance prediction from a first hit that is actually reached by the prescribed incoming state.

### 2. Ordered transfer when crossings merge — Theorem 4.3 and Corollary 4.5

An ordered-integral estimate controls transfer paths with arbitrarily close crossing locations under uniform finite-order gap assumptions. The estimates do not impose a minimum spacing. The coupled three-mode example exhibits destructive interference between direct and indirect paths, with an explicit cancellation scale. Varying a crossing parameter yields a continuum of limiting return positions or nonreturn through a fixed section. This is a signed mechanism, not a maximization of independent growth curves.

### 3. Complex and defective groups — Theorems 5.2 and 6.5; Corollaries 6.6, 7.5 and 7.6

For specified oscillator models, a saddle and finite-endpoint contribution compete and their phases determine cancellation. For structured merging Jordan groups the analysis gives transfer expansions and a quantitative clipped logarithmic loss, with corresponding exit shifts. For signed graded chains it identifies oscillatory factors and fractional scales: a negative corner can delay or advance the exit depending on chain length, and an exact zero can prevent return through the terminal section.

These results apply under the stated scale, ordering, gap and entrance hypotheses. They are not a general classification of interacting complex blocks.

### 4. Multiple zeros and nonlinear thresholds — Theorems 8.2, 9.2 and 9.4

A separate terminal-contact analysis treats multiple zeros of integrated growth. Linear contact counts and exact maximum tests distinguish tangency from a genuine first return. Under the stated nonlinear normal form, the paper derives a threshold and a late-hit law governed by the unstable action on a nonzero branch. The results keep track of first-hit positions, state and physical clock, and distinguish a delayed return from nonreturn even when Taylor data coincide.

See the [precise theorem summaries and hypotheses](reproduction/records/ACCEPTANCE.md). The unresolved cases include endpoint crossings that remove regular intervals, simultaneously interacting leading complex blocks, and late-contact dynamics with additional evolving slow coordinates; these are not assumed resolved by the present theorem.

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

The manuscript and its LaTeX source are distributed under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/). See [LICENSE.md](LICENSE.md) for scope and attribution.
