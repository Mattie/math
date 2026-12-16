# Verification

The paper’s Theorem 1 corresponds to two configured obligations in [Challenge.lean](lean/Challenge.lean). Both have implementations in [Solution.lean](lean/Solution.lean).

| Declaration | Statement |
| --- | --- |
| `ReciprocalFibonacci.exponent_bound` | Irrationality and the strict ordinary exponent bound with the exact rational threshold 2761839125/1000000000 |
| `ReciprocalFibonacci.all_numerators` | One positive cutoff for the strict reciprocal-power error bound for every sufficiently large natural denominator and every integer numerator |

For the first endpoint, the extended-real supremum uses unbounded natural denominators. At any positive exponent, reducing a fraction to denominator `b ≤ q` preserves the inequality. If the reduced denominators along an unbounded sequence were bounded, there would be only finitely many reduced fractions at distance at most one from the sum. They have positive minimum distance from an irrational sum, which conflicts with the error tending to zero. Conversely, reduced fractions occur among the unrestricted pairs. Positive exponents suffice for this supremum by nearest-integer approximation.

| Step of the proof | Lean source |
| --- | --- |
| Rational interpolation and the zero interval | [Chart.lean](lean/FibonacciBound/Chart.lean) and [Weights.lean](lean/FibonacciBound/Weights.lean), `range_expansion`, `weight_sum`, `weight_zeros`, `weight_positive` |
| Fibonacci rates and the series remainder | [Rates.lean](lean/FibonacciBound/Rates.lean) and [Series.lean](lean/FibonacciBound/Series.lean), `lg_weight`, `lg_kernel`, `raw_remainder` |
| Least-common-multiple increments, floor tests and integrality | [Divisor.lean](lean/FibonacciBound/Divisor.lean) and [Sieve.lean](lean/FibonacciBound/Sieve.lean), `clears`, `integer`, `from_test` |
| Exact finite certificate and cost | [Witness.lean](lean/FibonacciBound/Witness.lean), `MeasureScout.Example.verified` and `MeasureScout.Example.exact_cost` |
| Selection of a linear form for each denominator | [Transfer.lean](lean/FibonacciBound/Transfer.lean), `certified_forms`, `choose_index`, `denominator_bound`, `certified_exponent` |
| Strict decimal bound and final statement | [Exponent.lean](lean/FibonacciBound/Exponent.lean) and [Solution.lean](lean/Solution.lean) |

## Reproduction

From the `lean` directory, use the pinned Lean 4.35.0 toolchain and Mathlib revision in [lake-manifest.json](lean/lake-manifest.json). With the Mathlib cache available, run

```sh
lake exe cache get
lake build FibonacciBound Solution
lake comparator --config comparator.json
```

Lake Comparator’s source mode requires Linux and a working `bwrap` sandbox. The two proof placeholders in the Challenge are its obligations. The Solution imports only the proof modules and Mathlib.

The local candidate was built on Linux using the pinned dependency cache. [Comparator configuration](lean/comparator.json) was used with separate Challenge and Solution exports from the resulting build. Both endpoints passed. Both Solution declarations use only `propext`, `Classical.choice`, and `Quot.sound`. Stock Lean replay, verified con-ron and NanoDa accepted the same Solution export. Tests on small fixtures checked valid proof acceptance, ill-typed proof rejection, imported admissions and forbidden axioms. This evidence covers the local candidate. The Palomar verification workflow on GitHub Actions and registry review are pending.
