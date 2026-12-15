# Checking the six Lean theorems

The [Lean companion](lean/README.md) links each theorem in the [paper](paper.pdf) to its statement and proof. Run the [build and Comparator commands](lean/README.md#checking-all-six-theorems) from the `lean/` directory.

## Local verification

The combined project built with Lean 4.35.0 and Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. Comparator matched all six statements against the solutions using separate exports. Lean’s default kernel and NanoDa accepted the solution export. A separate con-ron replay in verified mode accepted 46,002 declarations including dependencies.

The six `sorry` placeholders belong to the independent statements in [Challenge.lean](lean/Challenge.lean). The [configuration](lean/comparator.json) permits only `propext`, `Quot.sound` and `Classical.choice` for the solutions.

## GitHub Actions

The [Palomar preflight](https://github.com/Mattie/math/actions/runs/49559145549) checked all six theorems in [this snapshot](https://github.com/Mattie/math/tree/2c37d07b0efbbe340a5ed3e9c64b2b9c1563a4da/preprints/The-maximum-number-of-zeros-of-a-p-adic-exponential-polynomial-December-14-2026/lean). Lean’s default kernel, con-ron and NanoDa accepted the proofs. This run checks the formalization independently of registry submission.

## File integrity

From the preprint directory, run

```sh
sha256sum -c SHA256SUMS
```

The [checksums](SHA256SUMS) cover the paper, source, citation, documentation and Lean project.
