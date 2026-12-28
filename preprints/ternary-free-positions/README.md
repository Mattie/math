# The maximum number of free ternary positions in a chain of seven or more powers of four has square-root order

Ryan Matthew Casper, 25 December 2026. [Paper](paper.pdf) · [Source](paper.tex)

At a fixed layer the exponent may change with the selected subset. Every other positive position in the first block must be zero. The four-position criterion assumes a/3 ≤ p < a/2. The order of growth and seven-row classification allow the whole lower half.

## Reproduction

From the lean directory with Elan installed, run

    lake exe cache get
    lake build Solution
    lake env lean Audit.lean

The toolchain is Lean 4.37.0. The Lake manifest pins Mathlib. The audit imports the solution and reports the types and dependencies of nine results.

For a separate check of the specification, run `lake build Challenge`. The nine `sorry` placeholders in [Challenge.lean](lean/Challenge.lean) state the obligations listed in [comparator.json](lean/comparator.json). The solution imports none of them. Building the two environments separately does not compare them. The [project metadata](lean/formalization.yaml) maps each target to its proof file.

| Paper | Lean source and target |
| --- | --- |
| Theorem 1 | [FourTest](lean/FourTest.lean), high_iff, high_realize, four_test, four_sharp |
| Theorem 2 | [FreeUpper](lean/FreeUpper.lean), free_bounds, and [SidonPositions](lean/SidonPositions.lean), independent_positions |
| Theorem 3 | [ThreeSpectrum](lean/ThreeSpectrum.lean), exact_three, two_free_spectrum, two_independent |

The formal upper bound is k² ≤ 2 max(0,a−5J−4)+k. The improvement by counting repeated differences is proved in Section 5 on paper only. The formal proof of Theorem 3 checks 55 pairs after gap estimates.

From this directory run Python 3.10 or later without optimization

    python scripts/check.py

The standalone integer check takes a different route through Theorem 3. Expect 253 zero-carry cases with 1,929,302 prefixes and 324 top-column cases with 314 prefixes. The 92 positive tests include finite examples of Theorem 1 and evaluate the powers directly. They do not replace the all-layer proofs.

Compile paper.tex with pdfLaTeX, repeating until the references stabilize.

## Rights

© 2026 Ryan Matthew Casper. All rights reserved in the manuscript, including paper.tex and paper.pdf. The [MIT license](LICENSE) covers the original Lean code and verification scripts in lean/ and scripts/ only. Dependencies retain their respective licenses.
