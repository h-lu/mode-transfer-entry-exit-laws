# Lean formalization of mode transfer and entry–exit laws

This is the source of the R2 formalization of the [77-page article](../reproduction/paper/first-return.pdf) by Haibo Lu (Shanghai Institute of Technology). It covers 30 selected statements, including coupled first-return laws, ordered transfer, frequency selection, moving Jordan groups, rotating pairs and terminal contacts. The [statement map](STATEMENT-MAP.tsv) gives the exact paper-to-Lean correspondence.

## Verification status

All 30 exact statement comparisons and local proof-side Lean elaboration / LeanChecker replays passed, with only the standard axioms `propext`, `Quot.sound` and `Classical.choice`. The reference Challenge modules intentionally contain proof placeholders; separate Solution modules contain the proofs and do not import Challenges. The local evidence reused unchanged compiled objects by digest, with changed modules replayed; it is not a clean independent rebuild. The original independent CI accepted 3 of 30 targets; 27 encountered a definition-comparison mismatch. This repair restores original definition dependencies for 26 further targets (local exact comparison passed, including a full local Comparator pass on Airy); the exit-clock target remains unresolved pending a compliant Challenge. New official CI is pending. This repository is not a Palomar registry acceptance.

## Build

Use the locked Lean 4.36.0 toolchain and Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. With network access, run `lake exe cache get`, then `lake build`. Proof dependencies are in [Proofs/](Proofs/); the 17 separately checked [Solution/](Solution/) modules implement the exact statements in [Challenges/](Challenges/). The Challenge and Solution environments are separate. The [19 comparator configurations](comparators/) identify all 30 targets; the official GitHub Actions matrix uses the corresponding per-group metadata. On the repair PR against the original verified commit, only the 16 repaired groups are run; the unchanged Bridge and Return reports remain valid for their exact source, and the failed exit-clock target is not claimed verified. A full run includes all 19 groups. Do not import standalone Challenge modules into the Solution environment.

## Scope and license

This verifies the listed formal statements, not every paragraph or numerical enclosure of the paper. The original article and its LaTeX remain CC BY 4.0. Original Lean code is Apache-2.0; third-party dependencies keep their own terms. See [licensing scope](../LICENSE-SCOPE.md). AI-assisted formalization with independent statement review.
