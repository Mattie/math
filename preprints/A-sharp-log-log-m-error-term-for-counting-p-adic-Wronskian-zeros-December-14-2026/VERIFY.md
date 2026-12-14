# Verification of the two theorems

The [Lean companion](../../formalizations/WronskianZeros/README.md) formalizes both claims in the [paper](paper.pdf). [Paper.lean](../../formalizations/WronskianZeros/Paper.lean) imports Mathlib alone. [Audit.lean](../../formalizations/WronskianZeros/Audit.lean) applies the final proofs to those definitions.

| Result | Declaration | Interpretation |
| --- | --- | --- |
| Theorem 1 | `paper_first` | The score equals the paper's G(m) divided by α. Both extrema are attained. For each n ≥ 3 the upper error is at least a positive multiple of log log m for arbitrarily large m. |
| Theorem 2 | `paper_second` | For n = 3, b = p^j and e = ⌈2αb⌉, the absolute error at m = p^e + b is bounded independently of j. |

Both counts include boundary zeros with multiplicity. The Lean proof uses a polynomial coefficient calculation after clearing denominators in the local estimate. For Theorem 2 it selects a radius using a weighted maximum of minors. These arguments replace the Laurent coefficient and integrated slope arguments in the paper.

See the [verification record](../../formalizations/WronskianZeros/VERIFY.md) for local kernel checks, the [manual workflow](../../verification/isolated-wronskian/README.md) for the separate hosted comparison, and [check.py](check.py) for the finite witness calculations. The 225 witness checks concern the construction alone. They do not prove the asymptotic statements.
