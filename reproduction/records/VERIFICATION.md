# Verification and limits of the evidence

This record concerns the article dated 27 December 2026. The [manifest](../SHA256SUMS) fixes the supplied inputs, programs, data, evidence and PDF. This record describes the author's calculations and checks. For the present text the checks use stored values, file comparisons and document builds. The integration, integer propagation, recurrence runs and matrix tests below are historical. None of these checks formally verifies a proof or program.

## Finite calculations

The mathematical specifications are in Appendix K. A finite enclosure combines comparison arguments with exact arithmetic on the stated data. Agreement of stored outputs alone does not prove the comparison arguments.

**Previously computed data.** The [manifest of the earlier run](evidence/previous-manifest.txt) and its [full transcript](evidence/previous-replay.log) are preserved byte for byte. That run regenerated all 11 data files and three vector figures from source, checked the two integer grids and the short recurrences and matched the then-current 62-file manifest. Its page counts and cross-references describe that earlier paper only. The old source tree and ZIP are unnecessary here. The transcript is a record of the computation, not a cryptographically authenticated attestation.

**Use in the current article.** `make evidence` pins the hashes of both historical files and checks the original digests of eight programs under `replication/`, 11 data files, three figures and the Python dependency list. The [short recurrence checker](../scripts/check_recurrences.py) differs by one letter in the docstring of `affine`. The [comparison](../scripts/verify_evidence.py) requires the Appendix K reference and restores the old letter F in memory before checking the historical digest of the entire file.

The recorded console output matches the JSON for both grids. This covers all seven tabulated first hits, the signs for the triple, the six frequency samples and nearby first hit, the scalar contact and the nonlinear clock. The grids, inputs, propagation and rounding rules, tests on the interiors of steps and output bounds are unchanged. The earlier integer and floating-point marches and short recurrence tests were not repeated for this edition. The mathematical arguments linking them to first hits are in the current paper.

**Stored initial contraction check.** Prior to \(-1\) in the first four rows of Proposition K.1, exclusion of a hit uses an analytic contraction estimate, separate from propagation of the numerical enclosure. An equality in absolute component magnitudes in the paper accompanying the earlier 62-file manifest was incorrect. The correction in (K.1) keeps the signed term \((y_1+y_k)^2/m\) in \(-2y^{\mathsf T}A(-1)y\). In the stored run four parallel processes matched the full quadratic form, checked the slopes on \([-2,-1]\) and computed strictly positive rational pivots for \((k,m)=(3,80),(4,80),(5,80),(5,64)\). The lists on the two grids agree. See [program](../scripts/initial_decay.py) and [output](evidence/initial-decay.log). The two forms of the endpoint contribution in and after (K.1) are algebraically equivalent. The correction left the propagated solutions and enclosures unchanged.

**Stored observable checks.** [Program](../replication/observables.py) and [output](evidence/observations.log) match all five ordinates in Figure 3 with the denominator at the computed root. In the example following (9.24), the measured logarithmic derivative, scaled coefficient and physical clock were compared to the frozen prediction and to a finer solve with 7613 nodes. The last two lines of the record compare the 6516- and 7613-node solves. The preceding two-mesh differences concern the coarser repetition in the CSV. Appendix J.4 and the [replication notes](../replication/README.md) give the distinct integration settings for the action and baseline, the branch corrections and the outgoing orbit. An exploratory collocation request at \(2\cdot10^{-9}\) reached the 60000-node cap and is not used. The comparison at \(t=0.06\) exceeds a sufficient smallness condition on the nonzero branch. It has no role in the proof of the threshold, its prefactor or an admissible radius.

## Rebuilding and checking the document

The recommended checks in the [README](../README.md) compile the paper with its supplied figures, without numerical integration. The PDF test checks all pages for upright A4 geometry, the word bounds returned by Poppler, text extraction and the destinations of internal links. It checks embedding of fonts and HTTPS syntax of external links, without querying those links. It also inspects all five figures as single-page vector PDFs. Figures 1–2 are schematics with editable TikZ sources. The historical comparison above covers Figures 3–5. The tests cannot check the mathematical meaning of a formula by extracting its characters.

The [concordance](RESULTS.csv) traces the 78 earlier numbered items, including 33 shared with the 59-page article. The source and printed-page tests match the current 71 distinct destinations, including 57 formal statements, definitions and constructions. The theorem heading can move to the page after the LaTeX anchor. In that case the table uses the printed page.

## Reference environment

| Component | Reference environment |
|---|---|
| Platform | Linux x86-64, Python 3.14.4, GNU Make 4.4.1 |
| Python dependencies | NumPy 2.5.2, SciPy 1.18.0, Matplotlib 3.11.1, pypdf 6.18.0 |
| Graphics dependencies | Pillow 12.3.0, fontTools 4.63.0, contourpy 1.3.3, kiwisolver 1.5.0, cycler 0.12.1 |
| Other packages | packaging 26.0, pyparsing 3.3.2, python-dateutil 2.9.0.post0, six 1.17.0 |
| Typesetting | TeX Live 2025/Debian, pdfTeX 1.40.28, latexmk 4.87, PGF/TikZ 3.1.11a for Figures 1–2 |
| Inspection | Poppler 26.01.0, MuPDF 1.27.0 |

The Makefile uses one numerical thread per process and UTC. Figures 3–5 preserve their original PDF epoch. Figures 1–2, the article and the ZIP use 27 December 2026. Archive hashes and the clean-build record for this edition are kept outside the ZIP to avoid self-reference. Full regeneration commands are supplied for users who wish to rerun the calculations.
