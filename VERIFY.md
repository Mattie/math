# Lean companion for the bordered Lambert determinants

## Building the Lean 4.35.0-rc4 port

This project ports the three Lean results at [b268792](https://github.com/Mattie/math/tree/b268792fdca834536dd190a8f1d89efadbf9af03/formalizations/LambertGap).
The formalized range is `b^406 < a^233`. The later range
`b^636 < a^365` lies outside this formalization.

Use Lean 4.35.0-rc4 and the pinned Mathlib revision
`1f414401f69059aa7eead47b53ee40bd38455eeb` in [the lock file](lake-manifest.json).
From the package root run

```sh
lake exe cache get
lake build LambertGap Solution Challenge
lake env lean -DwarningAsError=true Audit.lean
```

[Challenge.lean](Challenge.lean) restates the series, range, and three targets
independently of the proof. Only this specification permits placeholder warnings.
[Solution.lean](Solution.lean) imports the proved declarations. The comparison
targets and allowed axioms are in [lambert-comparator.json](lambert-comparator.json).

## Theorem map

Lean proves the combined preprint's main theorem for reduced rational bases `a/b > 1` with `b^406 < a^233`. The two unconditional corollaries cover `46/9` and `333/28`. Both use the unequal-border determinant. [Lean theorem and corollaries](LambertGap/Irrationality.lean) · [Combined paper](https://github.com/Mattie/math/blob/b268792fdca834536dd190a8f1d89efadbf9af03/preprints/A-wider-irrationality-range-for-rational-base-Lambert-series-December-3-2026/paper.pdf)

| Component | Lean statement |
| --- | --- |
| Real series, convergence and witness | `lambertValue_eq_tsum_pnat`, `summable_lambertSeries`, and `witness_logRatio_lt` verify the indexing, convergence for a real base above one, and the strict cutoff for `333/28`. `witness_of_irrationalityInWindow` assumes the general irrationality statement. [Source](LambertGap/Statement.lean) |
| Main range and examples | `irrationalityInWiderRange` proves `IrrationalityInWiderRange`. The power inequalities used in `irrational_fortySixOverNine` and `irrational_threeThirtyThreeOverTwentyEight` are checked with exact natural-number arithmetic. [Statements](LambertGap/Statement.lean) · [Proofs](LambertGap/Irrationality.lean) |
| Bordered matrix | `scaledCoreEntry_eq_add` gives the two blocks entrywise. `det_scaledCoreEntries` accounts for the scaling factor in the determinant with independent border widths. [Source](LambertGap/Determinant.lean) |
| Pole arithmetic | `pow_dvd_det_two_polynomial_families` derives determinant divisibility from pairwise node divisibility and a lower bound valid for every row partition. `pow_selected_collision_count_dvd_det_two_families` proves that the actual selected residue counts give such a bound. [Vandermonde lemmas](LambertGap/PoleSaving.lean) · [Collision count](LambertGap/CollisionCount.lean) · [Selected rows](LambertGap/ResidueGain.lean) |
| Local pole bound | The expansion at `p = ζ + X` realizes the two polynomial families. `clears_signedAllowance` proves the minimum of the high-index, row, and column allowances. `orderTop_fixedGap` and `orderTop_unequal` apply it to the two shapes at every level and every positive primitive root order. [Entrywise expansion](LambertGap/LocalMatrix.lean) · [Signed bound](LambertGap/LocalHighIndex.lean) · [Specializations](LambertGap/LocalShapes.lean) |
| Rational function | `rationalAtRoot_determinant` identifies the expansion with the determinant over the rational function field. `rootMultiplicity_rationalDeterminant` turns the signed bound into a comparison between the root multiplicities of its reduced numerator and denominator, for a nonzero determinant. [Source](LambertGap/RationalLocal.lean) |
| Global clearing | `exists_cleared_numerator` constructs the explicit common numerator. `rootMultiplicity_fraction_rationalDeterminant` applies to that unreduced representation. `exists_signedClearedPolynomial` cancels the monic cyclotomic product and identifies the resulting integral polynomial, with a base power accounting for the negative border indices. The fixed-gap and unequal-border wrappers use the exact cyclotomic ranges of the paper. [Common denominator](LambertGap/CommonDenominator.lean) · [Multiplicities](LambertGap/FractionMultiplicity.lean) · [Signed clearing](LambertGap/SignedClearing.lean) |
| Normalization and evaluation | `exists_normalizedSignedClearedPolynomial` removes the auxiliary base power given a nonnegative lower bound on the order of the determinant at zero. `exists_eval_normalizedSignedClearedPolynomial_unequal_real` evaluates the resulting identity at every real base above one. [Normalization](LambertGap/PolynomialNormalization.lean) · [Scalar evaluation](LambertGap/SignedEvaluation.lean) |
| Finite order at zero | `orderTop_det_triangularRational` gives the binomial cut cost by cancellation of colliding path families. `orderTop_borderedRationalDeterminant` lifts it to the full determinant, allowing any monotone nonnegative labels and deducting both border costs. `orderTop_fixedGap_origin` and `orderTop_unequal_origin` specialize to the paper's exact indices at every level. The unequal bound uses the maximum of the two orientations. [Triangular minor](LambertGap/OriginTriangular.lean) · [Bordered determinant](LambertGap/OriginBound.lean) · [Both shapes](LambertGap/OriginShapes.lean) |
| Finite normalization exponent | `exists_eval_normalizedSignedClearedPolynomial_unequal_real_of_le_originCost` applies the origin estimate directly. It gives the integer polynomial identity for any natural exponent at most the signed finite origin cost. [Source](LambertGap/OriginShapes.lean) |
| Cubic normalization and infinity degree | `unequalNormalizationExponent_bounds` gives the cubic normalization with its quadratic error, and `twice_intDegree_unequal_le` gives the explicit degree bound at infinity. [Origin](LambertGap/OriginCubic.lean) · [Infinity](LambertGap/UnequalInfinity.lean) |
| Real-axis estimate | The finite expansion factors into three geometric determinants on each surviving pair of subsets. All terms have one sign, and the two smallest lists give a positive lower bound through the limit. `unequalRealAxisEstimate` also uses the monomial exponent and the geometric sum bound to prove the decay rate. [Expansion](LambertGap/RealExpansion.lean) · [Uniform bounds](LambertGap/RealTruncationBounds.lean) · [Decay rate](LambertGap/UnequalRealAxis.lean) |
| Signed cyclotomic degree | The discrete allowance is an exact sample of the unequal pole profile. Lean checks 417 closed rational panels above `1/64` and bounds the remaining small orders with the reciprocal totient moment. `unequalSignedDegreeEstimate` uses these bounds directly on the totient-weighted sum. [Sampling](LambertGap/UnequalProfiles.lean) · [Panel certificate](LambertGap/UnequalPanelData.lean) · [Degree estimate](LambertGap/UnequalSignedDegree.lean) |
| Constants | `originCost_is_minimum` identifies the minimizer in the continuous origin bound, and `originConstant_eq` evaluates that bound. `analyticCutoff_gt_of_integral_bound` assumes the signed integral's explicit rational upper bound. [Minimizer](LambertGap/CutoffMinimizer.lean) · [Integration](LambertGap/CutoffOrigin.lean) · [Cutoff](LambertGap/Cutoff.lean) |
| Unequal-border cutoff | `originConstant_ge` integrates one direction of the relaxed origin bound and includes the border cost. The decay and infinity constants are evaluated exactly. `cutoff_gt_of_integral_le` proves the cutoff exceeds `233/406` given the stated rational upper bound on the signed integral. [Source](LambertGap/UnequalCutoff.lean) |
| Specialization | `cast_clearedEval` verifies denominator clearing. `irrational_of_specialized_polynomials` gives the contradiction when nonzero integer polynomial evaluations satisfy a negative logarithmic bound. [Source](LambertGap/IntegerSpecialization.lean) |

The preprint's Python certificate checks the continuous integral enclosures by exact rational calculations. The Lean proof of the main theorem uses a bound on the discrete signed degree derived from the same affine pole branches. [Python certificate](https://github.com/Mattie/math/blob/b268792fdca834536dd190a8f1d89efadbf9af03/preprints/A-wider-irrationality-range-for-rational-base-Lambert-series-December-3-2026/certificate.py)


## Verification history

The [hosted check](https://github.com/Mattie/math/actions/runs/47391483393)
covers the original Lean 4.33.1 snapshot. The port retains its three
statements and updates module visibility and Mathlib calls.

A local build with pinned cached dependencies audited 111 declarations.
Each used a subset of `propext`, `Classical.choice` and `Quot.sound`.
Comparator matched the three targets. Lean, con-ron and standalone NanoDa
accepted the same solution export (SHA-256
`cefc8171f1814978aa266397c4f854e7a07f95ffbac70f6ef1247a134b68ce2b`).
The bundled NanoDa process was stopped under memory pressure before the
standalone replay. These results describe the local check of the port.

[Sources, attribution and statement mapping](formalization.yaml) · [MIT licence](LICENSE)
