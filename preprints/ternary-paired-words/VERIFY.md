# Proofs and verification

The [paper](paper.pdf) treats seven, eight and nine powers. The parameter $J$ counts cubings, so there are $J+1$ rows. The six statements are in [Challenge.lean](lean/Challenge.lean). Their proofs are imported by [Solution.lean](lean/Solution.lean), independently of the challenge. Only the challenge uses placeholders. The [Palomar metadata](lean/formalization.yaml) and [comparison targets](lean/comparator.json) list the same six declarations.

## What the proofs cover

The names in the table belong to the namespace `Erdos406Runs.Intervals.Paired`, except for the interior realization results in its parent namespace.

| Paper | Formal result |
|---|---|
| Theorem 1, seven rows | [allColumns](lean/PairFormula.lean) checks the two parities. [seven](lean/SevenWords.lean) gives seven clean integers. [sevenRows](lean/Classification.lean) gives powers at every positive width. |
| Lemma 2, common slope | [nextColumn and nextLetter](lean/Arithmetic.lean) give equivalences in both directions, down to the unrestricted carry at width zero. [initial_works](lean/ToRows.lean) identifies the initial state with the local condition on the rows. |
| Section 4, all word lengths | [The certificate obligations](lean/Certificate.lean) check both successors and the zero tail at every node. [J7.verified](lean/Closure7.lean) and [J8.verified](lean/Closure8.lean) check 236 and 258 nodes respectively by kernel reduction. [Verified.result](lean/Correct.lean) extends the checks to every word and all larger widths by induction and truncation. |
| Theorem 1 and Corollary 3, eight and nine rows | [avoidance7 and avoidance8](lean/Forbidden.lean) relate the finite prefix matches to the displayed factors. [eight and nine](lean/Classification.lean) combine them with the carry equivalence and the [interior criterion](lean/Universal.lean). |
| Section 5 | [sharpEight, sharpNine and unbounded](lean/Sharp.lean) give witnesses at every asserted length, failure one digit later, and the obstruction to every bounded factor test. The latter uses [no_bounded_factors](lean/Language.lean). |

The seven-row statement uses a binary function on the integers that vanishes off $[0,m)$. The other statements use lists. The coefficient definition in [CarryWords.lean](lean/CarryWords.lean) reads the low end first. The carries in [Carry.lean](lean/Carry.lean) are stored with the bias $A_j$ described in Section 4. The code uses the digits of the first two rows directly. Only their difference enters as a slope digit. The finite calculations use no enumeration of exponents.

The six targets state occurrence with existential $e,p,x$ under the [specified remainder condition](lean/IntervalData.lean). The common cut and arbitrarily large exponents in Corollary 3 follow from `universal` and `realizeClean` in [Universal.lean](lean/Universal.lean), included from the companion preprint *Exact counts of ternary digit arrays in a chain of powers of four*. The 30 files in the import closure of [Universal.lean](lean/Universal.lean) are shared source files. The present package includes its own copies so that it can be built separately. The target `unbounded` uses the threshold width for each word. The paper also takes one width large enough for three words simultaneously.

## Reproduce the checks

Use Lean 4.37.0 and the exact [Lake lock](lean/lake-manifest.json). From this directory, with Elan, Git and Python 3.10 or later available, run

```sh
cd lean
lake exe cache get
lake build Solution
cd ..
python scripts/check.py
```

The [standalone calculation](scripts/check.py) needs only the Python standard library. It uses signed carries and reconstructs the factor matcher from the printed words. Its [output](evidence/finite.txt) includes both witness tests and the numbers of reachable vectors and pairs. The Lean proofs depend on neither the script nor its output.

For a fresh source audit, use a separate built checkout of Mathlib at `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`, with its own pinned dependencies under `.lake/packages`. Supply the path to the Lean executable itself, for example the path returned by `elan which lean` inside the project.

```sh
python scripts/verify.py --lean /path/to/lean --mathlib /path/to/mathlib4 --receipt audit.json
```

The [auditor](scripts/verify.py) checks hashes in [spec.json](lean/spec.json), verifies dependency revisions and tracked files, builds the solution closure from an empty project object directory, and prints definitions, types and transitive axiom reports. It first accepts a proved control and rejects an imported admission and an unrelated axiom. Use a new receipt filename. The receipt includes local paths. The Python scripts require assertions enabled.

A [separate Lake build](evidence/lake.json) compiled both Challenge and Solution from a separate copy with local package overrides. The [local source receipt](evidence/source-check.json) records the exact files, controls, toolchain, dependency identities and six axiom reports. The [elaborated statements](evidence/statements.txt) give the definitions and target types. The permitted axioms are `propext`, `Quot.sound` and `Classical.choice`. The audit reuses built dependencies. It does not establish an independent kernel replay, a comparator result or acceptance by Palomar.

The supplied PDF was built from [paper.tex](paper.tex) using Tectonic 0.15.0. From the paper directory run `tectonic paper.tex`. PDF metadata and installed fonts can vary. The [checksums](SHA256SUMS) identify the supplied artifacts.

### Scope of the local receipts

The local receipts refer to the [original inventory](https://github.com/Mattie/math/blob/e02ca86c5be9479af686c7e1a5e63ed87d66af2d/preprints/ternary-paired-words/lean/spec.json). The proof sources, theorem statements and comparison targets are unchanged. The separate challenge now uses the same power instances and pattern matchers as the solution so that Lean's Comparator can compare the compiled definitions directly. The [current inventory](lean/spec.json) records the revised challenge hash.
