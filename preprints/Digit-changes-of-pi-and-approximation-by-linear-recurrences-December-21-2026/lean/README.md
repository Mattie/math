# Lean proofs for the digit and approximation bounds for π

[PiHeadline.lean](proof/PiHeadline.lean) gives both counting theorems in terms of standard Mathlib definitions. The [verification guide](../VERIFY.md) compares each with the paper.

| Declaration | Result |
| --- | --- |
| `PiHeadline.digit_counts` | Theorem 1. For all sufficiently large N the number of adjacent changes in every integer base b ≥ 2 and the number of occurrences of each binary digit exceed (log N)²/10. One threshold works throughout. |
| `PiHeadline.rational_count` | Theorem 18. For each fixed C > 4 and all sufficiently small ε > 0, the set of distinct rationals p/q with reduced denominator q ≥ 2 and error at most q^(−2−ε) is finite and has size at most C ε⁻² log(1/ε). |

## Build

Install Python 3.10 or later, [Git](https://git-scm.com/) and [Elan](https://github.com/leanprover/elan). From this directory run

```sh
lake exe cache get
lake build
lake env lean -DautoImplicit=false -DwarningAsError=true PiProofAudit.lean
lake env python3 check.py --jobs 2
```

Elan selects Lean 4.34.1 from `lean-toolchain`. Lake fetches the Git dependencies using `lake-manifest.json`, including Mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612`. The first command retrieves Mathlib's precompiled cache. If the cache is unavailable, `lake build` can compile the dependencies from source. Keep the shipped manifest to reproduce the dependency versions. The default target is `PiProofAudit`, which imports `PiDigitResults` and prints the theorem statements and their transitive axioms. All 17 baseline endpoints use `propext`, `Classical.choice` and `Quot.sound`.

The last command verifies the [source inventory](sources.json), compiles the 187 additional modules under `proof/` in a temporary directory with warnings treated as errors and checks the axiom lists of both counting theorems. These are the same three axioms. Substitute `python` if that is the name of your Python 3 executable. Use `--jobs 1` to reduce memory use.

The two proofs share the [interpolation theorem](proof/JetsProp15.lean), the [trial columns](proof/AssemblyTrialSpan.lean) and the [mean degree estimate](proof/MeanTransport.lean). Their final applications are in [CutoffMixedMinors.lean](proof/CutoffMixedMinors.lean) and [OrdinaryTheorem.lean](proof/OrdinaryTheorem.lean). The Section 8 calculations are included in the same build.

## Baseline results

In this table only, write G(x) = (log x)^(3/2) / log log x, using natural logarithms. In the paper F has a square root in the denominator. The two `PiHeadline` theorems above strengthen the corresponding counting estimates in this table.

| Declaration | Result |
| --- | --- |
| `PiDigits.uniform_changes` | At least c G(N) adjacent changes eventually, with common c > 0 and threshold for all integer bases b ≥ 2. |
| `PiDigits.binary_counts` | At least c G(N) occurrences of each bit eventually. |
| `PiDigits.binary_frequency` | The binary prefix mean has distance at most 1/2 − c G(N)/N from 1/2 eventually. |
| `PiDigits.frequency_bound_limit` | That upper bound on the distance tends to 1/2. |
| `PiDigits.rational_count` | For 0 < ε ≤ 1, the reduced rationals p/q with q ≥ 2 and absolute error at most q^(-(2+ε)) form a finite set of size at most 32(18 + 964·409600)·12² ε^(-3) log²(2/ε). |
| `PiDigits.selected_bands` | For any set of at least J dyadic bands and a bit chosen independently per band, the total count of the chosen bits is at least c J^(3/2)/log J for large J. |
| `PiDigits.moving_windows` | For fixed positive M and T, outside an explicitly bounded finite set of scales j, every window starting in [2^j, 2^(j+1)) with length L satisfying M L ≥ 2^j contains at least T of each bit. |
| `PiDigits.binary_lags` | At least c G(⌊N/d⌋) equal pairs and at least that many unequal pairs at positive lag d, for large ⌊N/d⌋. |
| `PiDigits.finite_exclusion` | Explicit exclusion of a finite tuple of written approximants with the stipulated denominator form, accuracy, initial size and multiplicative spacing in the ceiling logarithms. |
| `PiDigits.affine_distance` | Hamming distance at least c G(⌊N/(d+1)⌋) from any word satisfying a real affine recurrence of order at most d on the prefix, for large ⌊N/(d+1)⌋. |
| `PiDigits.improvement` | The ratio of the earlier (log N)^(5/4)/(log log N)^(3/4) rate to G(N) tends to zero. |
| `PiDigits.pieces` | At least c G(⌊N/(d+1)⌋) deleted positions are required if each intact interval satisfies its own real affine recurrence of order at most d, for large ⌊N/(d+1)⌋. |
| `PiRank.sparse` | Quantified lower bound on approximation error after a bounded sparse signed binary correction, with explicit ranges on the scaling and exponents. |
| `PiRank.lower` | Order at least (1/2 − ε)N eventually for length-N binary windows starting at positions at most C N with at most E edits, for fixed C and E. |
| `PiRank.upper` | Every binary word of length N admits a real affine recurrence of order at most ⌊N/2⌋ under the stated window convention. |
| `PiRank.edited_limit` | The least order divided by N tends to 1/2 for the bounded-edit window families above. |
| `PiRank.prefix_limit` | The least order divided by N tends to 1/2 for binary prefixes of π. |

The exact statements are in [PiDigits.lean](PiExchangeComplexity/PiDigits.lean), [Pieces.lean](PiExchangeComplexity/Pieces.lean), and [PiRank.lean](PiRank.lean). The first digit after the radix point has index zero. The rates in the table use natural-number division where the statements do. For the order statements, a bound d allows a recurrence pivot m ≤ d and tests shifts j with j + d strictly within the relevant word. The coefficients are real.

## Licensing

[LICENSE-MIT](LICENSE-MIT) covers the Lake configuration, the original top-level Lean modules other than `SupportCore.lean` and `PiExchangeComplexity.lean`, and these original modules in `PiExchangeComplexity/`: `Balance.lean`, `ContinuousCount.lean`, `PiDigits.lean`, `Pieces.lean`, `RankBudget.lean`, `RankGap.lean`, `RankScale.lean`, and `RateLimits.lean`. The other baseline Lean sources retain [Apache-2.0](LICENSE).

The MIT license also covers [check.py](check.py) and the original code in `proof/`. The adaptation of PiExchangeComplexity in [OrdinaryPacking.lean](proof/OrdinaryPacking.lean) retains Apache-2.0. The seven PNT+ adaptations listed in [NOTICE](NOTICE) retain the [PNT+ license](PNT-PLUS-LICENSE). Other incorporated code and adaptations retain their upstream terms. Lean and Mathlib are fetched separately under their own terms. These code licenses do not cover the manuscript.
