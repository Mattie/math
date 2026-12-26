# Verification of the results on π

The source project uses Lean 4.34.1. The [two counting theorems](lean/proof/PiHeadline.lean) use floors, finite sets and rational numbers from Mathlib. No hypothesis about the digits or rational approximations of π is assumed.

## Theorem 1

In `PiHeadline.digit_counts`, the eventual quantifier on N precedes the quantifier on the base. For each b ≥ 2 the digit at index k is ⌊π b^(k+1)⌋ mod b, so index zero is the first digit after the radix point. The first count tests adjacent pairs at indices 0 through N − 2. The binary count tests all N positions separately for each digit. Both lower bounds are strict, with the natural logarithm and divisor 10.

## Theorem 18

In `PiHeadline.rational_count`, each fixed real C > 4 works for all sufficiently small positive ε. The proof gives finiteness and an upper bound of C ε⁻² log(1/ε). This is the upper estimate with coefficient 4 + o(1) in the paper. It gives no matching lower estimate. The set contains rational values with canonical reduced denominator q ≥ 2, and the error test includes equality.

## Other statements

The [baseline audit](lean/PiProofAudit.lean) names 17 results. Its [declaration guide](lean/README.md) distinguishes the earlier counting estimates from the two theorems above.

| Paper | Scope of the formal result |
| --- | --- |
| Theorem 2 | For cuts, edits and lagged pairs the formal bound has order (log X)^(3/2) / log log X at the corresponding scale X. The stronger bound with a square root in the denominator is in the paper. The cut set can contain the first digit of each piece after the first. |
| Theorem 4 | `PiRank.edited_limit` proves the limit 1/2 for one binary block of π, offset O(N) and a fixed bound on the number of edited bits. The result for several powers and edits on whole intervals is proved in the paper. |
| Theorem 7 | `PiDigits.finite_exclusion` uses the written denominators. Since the separation factor exceeds one, the adjacent inequalities and initial cutoff imply the all-pairs inequalities and all the cutoffs used in Lean. |
| Corollary 9 | `PiDigits.rational_count` gives the explicit upper bound with log²(2/ε) for 0 < ε ≤ 1. This declaration differs from `PiHeadline.rational_count`. |
| Section 6 | `PiDigits.moving_windows` gives the explicit count of exceptional binary scales. For J selected bands, `PiDigits.selected_bands` gives a lower bound of order J^(3/2) / log J. |

## Running the checks

Follow the [build instructions](lean/README.md) in a fresh copy. The two commands after the Lake build perform different checks. The first displays the 17 baseline statements and their transitive axioms. The second compiles the 187 modules used by the two counting theorems in a fresh output directory and checks both axiom reports. Each report names only `propext`, `Classical.choice` and `Quot.sound`.

[Verification data](lean/verification.json) records the source identities and the result of a separate comparison with statements compiled independently of the two proofs. Lean and Nanoda accepted the exported proofs. The strict Nanoda run checked 133,852 declarations. After comment changes to seven adapted PNT+ files, we rebuilt the 187 modules against the same compiled dependencies and compared the resulting proof export byte for byte with that accepted export. The file hashes and printed conclusions refer to the supplied sources.

The build commands reproduce the source and axiom checks. The separate kernel comparison used the Lean 4.36.0 comparison tools and a 1,489,768,002-byte solution export. The comparison inputs and checker binaries are outside the source distribution.
