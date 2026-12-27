# Mode transfer and entry–exit laws for coupled slow–fast systems with spectral crossings

Haibo Lu, Shanghai Institute of Technology  
27 December 2026

[Complete article](paper/first-return.pdf) · [LaTeX](paper/first-return.tex) · [Results and hypotheses](records/ACCEPTANCE.md) · [Reproduction details](replication/README.md)

For a prescribed initial vector, how much of the solution reaches the expanding direction and when does its full norm first regain the initial radius? Theorem 2.5 gives two ways to compute the transmitted amplitude and estimates the first hit and the elapsed time. Sections 4–7 evaluate the transmission in several classes of crossings. Sections 8–9 treat a multiple zero of accumulated growth. Section 10 describes the unresolved cases. Appendices A–K contain the technical proofs and the specifications of the finite arithmetic checks.

## Checking the supplied article

The archive expands to `first-return/`. Run the following in that directory, using the supplied vector graphics and data. No network, other paper or external dataset is required.

```sh
make verify
make evidence
make paper
make check
```

* `make verify` checks [SHA256SUMS](SHA256SUMS) before any local rebuild. The manifest excludes itself and the ZIP.
* `make evidence` matches the fixed computation files to a recorded clean run, compares the two rational grids to its transcript and checks the stored contraction and collocation records. Its scope is documented in [Verification](records/VERIFICATION.md).
* `make paper` uses `build/` for intermediate files and writes `paper/first-return.pdf`.
* `make check` compares stored results, physical units and plotted quantities. It checks printed references, the concordance, the PDF and, after a build, the LaTeX labels and log. It does no numerical integration.
* `make bundle` checks the files and creates `first-return.zip` if they still match the supplied manifest.

## Reader diagrams

Figures 1 and 2 are schematics. [Figure 1](diagrams/passage.tex) relates the changes of the leading mode in (4.9) to two signed paths. [Figure 2](diagrams/matching.tex) shows the mixed data, the matching point and the hit on the frozen outgoing orbit in Theorem 2.5. The two drawings share [a TikZ setup](diagrams/drawing.tex) and require no data files.

To regenerate just these two vector PDFs and the paper, use the following commands with pdfLaTeX and PGF/TikZ installed.

~~~sh
make diagrams
make paper
make check
make verify
~~~

The last command compares bytes with the reference environment. Figures 3–5 use the separate [plotting program](replication/figures.py).

## Optional recomputation

The [replication notes](replication/README.md) explain each calculation and command. Use `make initial-decay` for the four exact chain tests and `make refine-contact` for the finer floating-point mesh and a separate evaluation of the frozen orbit. Neither overwrites the reference records.

For a full rerun, `make replay` checks the reference files, copies only text inputs and the manifest into a new `build/replay-*/` folder and invokes `make reproduce` there. This regenerates 11 data files, five figures and the paper, performs the recurrence and focused checks, then compares file bytes and rebuilds the ZIP. The two log files for the focused checks remain supplied evidence. Reruns print their new values to the console. If a ZIP is present in the starting directory, its bytes must match the rebuilt ZIP.

Library versions, fonts, TeX and compression can affect byte identity. For substantive comparisons on a different platform use `make reproduce` **in a second working copy**. It overwrites local data, figures and the paper. Preserve the reference manifest for all comparisons.

Use GNU Make, Python 3, GNU `sha256sum`, pdfLaTeX with latexmk and the Poppler tools `pdftotext` and `pdffonts`. The paper uses the AMS class and packages, Latin Modern, mathtools, graphicx, microtype and hyperref. The tested Python versions are in [requirements.txt](requirements.txt). The checks of supplied data and PDF require pypdf. Full regeneration also uses NumPy, SciPy and Matplotlib.

## Supporting records

* [Results and hypotheses](records/ACCEPTANCE.md) identifies the available error estimates and the restrictions on using them.
* [Literature audit](records/LITERATURE.md) records the scope and limits of the source comparisons.
* [Concordance](records/RESULTS.md) and [table](records/RESULTS.csv) trace the earlier 78 numbered results, including the original locations of omitted material. This historical lookup is the only use for those separate papers.
* [Verification](records/VERIFICATION.md) explains which calculations produced the stored data and which checks use only the stored records. The paper discloses extensive use of OpenAI Codex.
