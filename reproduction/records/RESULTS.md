# Result concordance

[RESULTS.csv](RESULTS.csv) is the complete table. It has one row per numbered theorem, proposition, lemma, corollary, definition or construction in the frozen 145-page paper. The table includes its original number, kind, printed page, label, project-relative source file and opening line. The next fields give its disposition, target labels in the standalone paper, numbered targets with printed pages and the mathematical reason for any change. Page numbers refer to the supplied PDFs. Old files are needed only to consult the earlier material.

The 145-page source has 18 theorems, 25 propositions, 14 lemmas, 15 corollaries, four constructions and two definitions. All 33 numbered entries of the 59-page baseline have the same numbers and labels in the 145-page manuscript. The `page_59` column identifies those rows. This is a concordance of statements. It does not assert literal identity of proofs across drafts.

| Disposition | Rows | Meaning |
|---|---:|---|
| kept | 36 | The named result and its argument appear in the article, with the current notation and hypotheses. |
| combined | 16 | The result is incorporated into another argument or a more general statement. Some intermediate constructions or error estimates have changed as explained in the table. |
| partial | 6 | Only the specified conclusions appear. The remaining parts stay in the frozen source at the recorded location. |
| archive | 20 | The work remains in full at the recorded location and is not used as an unproved input. |

The totals count original statements. Several rows may point to one argument in the article. Conversely one result can require several new statements. For example the first-return theorem incorporates the original terminal test and the joining proposition. Its proof supplies the growth bound in the uncomputed interior and handles the case of an exponentially small transmitted coefficient separately. A local scalar can be available in closed form, from a controlled approximation or only from solving a linear problem.

## Locating the omitted material

| Original numbers | Material retained in the earlier source |
|---|---|
| 2.3 (part), 3.5, 4.1–4.6, 5.7 | Component switching times, the Weber reduction of a fixed defective pair, its gamma formula, genericity and nonlinear switching. Appendix H covers the fixed-data power calculation by a different method. |
| 6.1–6.2, 6.4, 7.1 | Further two-dimensional branch and resonance examples and an infinitely flat rotation. The comparison with a unique critical axis uses 6.3. |
| 13.3, 13.7, 13.8 (part) | The infinitely flat merger, the quadratic bump and the latter's return law. |
| 14.1–14.4, 14.6 | The coalescing Weber pair and its tuned zeros, and separate asymptotics of a singular triple. The current moving graded theorem incorporates 14.5. |
| 15.3, 16.7, 16.8 (part) | The flat peak and more general implicit criteria without finite contact order. |
| A.1 and A.3 (parts) | Extra numerical enclosures tied to omitted applications. Their original code and outputs remain in the two earlier packages. |

An entry marked `partial` can also occur in a range in this table. For exact boundaries and source lines consult the CSV. Original unnumbered examples, plots and computational explorations are preserved with their sections, including the symmetric power calculation following 10.2. No assertion about uniform coalescence of a size-two defective pair is inferred from the stationary calculation.

## Frozen references in the original project

| Project-relative path | SHA-256 |
|---|---|
| `paper/entry-exit.pdf` | `1c7e7700a6fc64af450283f656abcbddf0fab9629caca84a2829d8af8e90ee30` |
| `entry-exit-research.zip` | `87bd8368822abac94d224ddb6501e1b1c06b43968211c95f85a923bfd6c83d3c` |
| `enhanced/paper/entry-exit.pdf` | `b8051612aebe0305fec07feab329c6eb1f488a7e26862dc63e212c4d921a29f5` |
| `enhanced/entry-exit-extended.zip` | `6dca1b8adcc8d8a6958ef0faffed1ea5ef373a40f3549df90173dba4e1696b29` |

All old source lines are relative to the project at handoff. The old sources and archives are separate from the standalone package. The paper, computation and verification scripts run without them.
