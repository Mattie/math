# Lambert series release verification

The frozen candidate pairs the [preprint](../../preprints/A-wider-irrationality-range-for-rational-base-Lambert-series-December-3-2026/README.md) with its [Lean formalization](../../formalizations/LambertGap/VERIFY.md). The three targets are the theorem for coprime naturals `a > b ≥ 1` with `b^406 < a^233` and its corollaries at 46/9 and 333/28.

[Challenge.lean](Challenge.lean) expresses the theorem and examples using Mathlib and a separately written definition of the infinite sum. Its admitted proofs serve as statements for comparison. [Solution.lean](Solution.lean) imports the candidate's existing declarations. The check compares their types, audits the transitive axioms, and requires both the Lean and Nanoda kernels to accept the solution export.

For local preparation, run from the repository root:

```sh
python3 -I -B verification/isolated-lambert-gap/verify.py
python3 -B -m unittest discover -s verification/isolated-lambert-gap -p test_verify.py
```

The [source manifest](source-sha256.json) records the exact paper, proof, dependency locks, specification, verifier, and workflow bytes. The verifier builds with fresh scratch space and generated Lake configuration. It prepares the pinned Mathlib cache before staging the candidate. The isolated job exercises the valid, mismatch, forbidden-axiom, and imported-admission fixtures and checks candidate and dependency identities again after comparison.

The workflow uses Lean 4.33.1, the Comparator and exporter revisions tagged for Lean 4.33.0 built against 4.33.1, and the Nanoda revision used for the [square-sine replay](../isolated-square-sine/VERIFY.md). The run checks that this Nanoda pin contains the recursive-field fix. The official Mathlib cache supplies upstream dependency objects. Comparator uses the same in-memory solution export for both kernels.

[The hosted workflow](../../.github/workflows/isolated-lambert-gap.yml) starts on candidate updates to the verification branch. It also supports manual dispatch after GitHub registers the workflow. A successful result requires a completed run and an audit of the exact commit, its receipt, controls, three target names, and both kernel diagnostics. [Local proof verification](../../formalizations/LambertGap/VERIFY.md) records the existing Lean replay.
