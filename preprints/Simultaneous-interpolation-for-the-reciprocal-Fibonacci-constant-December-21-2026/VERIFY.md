# Verifying Theorem 1

[The paper](paper.pdf) concerns the full reciprocal Fibonacci series, with $F_1=F_2=1$. The proof has two conclusions.

* [`ReciprocalFibonacci.exponent_bound`](lean/Solution.lean) states irrationality and the strict upper bound $\mu(\xi)<2.759639$.
* [`ReciprocalFibonacci.all_numerators`](lean/Solution.lean) gives a single positive threshold. For every natural denominator at least that large, $|\xi-p/q|>1/q^{2.759639}$ for every integer numerator. The proof does not give an explicit threshold.

Lean represents the decimal by the rational number $2759639/1000000$. The proof first rules out arbitrarily large denominators with error strictly below $q^{-2.759638997}$. The difference between the two exponents is essential for the strict signs.

## Reproduce the checks

Run the following commands from the directory containing the paper. Use Python 3.10 or later with assertions enabled. The script uses no external data or packages.

```sh
sha256sum -c SHA256SUMS
python3 check.py
```

The script checks finite identities for the transfer matrix, the multiplier, the direction at a quadratic root and the local divisors. It checks the 8,704 intervals in (21) and the 462 additional intervals in (22), with 231 even and 231 odd values of $h$. It verifies the rational coefficients of the column estimate in Section 10.4. Its last comparison gives $-26<10^{13}\mathcal{E}<-25$ using rational arithmetic. It should finish with `All finite checks passed.` The limiting arguments and the passage to the exponent are in the paper and the Lean proof.

Build the typeset paper with `tectonic paper.tex`. The [source](paper.tex) includes the bibliography. For the paper here, Tectonic 0.15.0 with `SOURCE_DATE_EPOCH=1797850080` reproduces the build timestamp. Other TeX installations or resource bundles may produce different bytes.

### Lean build

The [toolchain](lean/lean-toolchain) selects Lean 4.37.0. The [manifest](lean/lake-manifest.json) pins Mathlib to `b19a33db3379b26e9dd8e640ee93c4f0548fca0a` and records the other eight dependencies. From the paper directory, use

```sh
cd lean
lake exe cache get
lake build Solution
lake build Challenge
```

The two `#print axioms` commands at the end of [Solution.lean](lean/Solution.lean) should report only `propext`, `Classical.choice` and `Quot.sound`. This file imports the proof. [Challenge.lean](lean/Challenge.lean) imports only Mathlib. Its two `sorry` declarations supply the propositions for comparison and produce two expected warnings. No proof module imports Challenge.

### Statement comparison

For a separate comparison use a fresh copy of the `lean` directory without a pre-existing `.lake`. Run the following there on Linux as an unprivileged user with Bubblewrap installed, user namespaces enabled and the pinned dependencies accessible.

```sh
lake comparator --config comparator.json --json
```

The [configuration](lean/comparator.json) selects both declarations and the three permitted axioms. Check for an accepted verdict, agreement of the statements and successful kernel and axiom checks. Compare the definitions with the paper as well. In both files the series is indexed by $j+1$ for $j$ starting at zero. The exponent is an extended-real supremum over exponents realized with unbounded natural denominators. Reduction of a fraction only weakens the error requirement at positive exponents. Infinitely many such approximations to an irrational number with errors tending to zero cannot reduce to a finite set of fractions.

## Following the argument

The table gives entry points in the proof. Each link names a declaration in the linked module.

| Section | Step | Lean declarations |
| --- | --- | --- |
| 2 | Two consecutive remainders | [`row_moment`](lean/Moments.lean), [`wr_ne`](lean/Adjacent.lean), [`error_sandwich`](lean/Errors.lean) |
| 3 | One multiplier for the pair | [`paid`](lean/Clearing.lean), [`clears_row`](lean/BothRows.lean), [`multiplier_limit`](lean/Sizes.lean) |
| 4 | The two-index step | [`stride_div`](lean/Stride.lean), [`primitive_identity`](lean/PrimitiveIdentity.lean), [`primitive_det`](lean/PrimitiveIdentity.lean) |
| 5 | Independence and the number of rows | [`golden_shifted_det_ne_zero`](lean/ThinGoldenInvariant.lean), [`fieldMatrix_onto`](lean/Coordinates.lean), [`verified_count`](lean/BoundedCounts.lean) |
| 6 | The integral minor and its divisors | [`paired_estimate`](lean/PairedEstimate.lean), [`verified_combined_order_sample_dvd`](lean/SampleSplitCombined.lean) |
| 7 | Vanishing at two crossings | [`indexLaurentDouble_equal`](lean/IndexDoubleIdentity.lean), [`indexDoubleLong_zero`](lean/IndexDoubleLong.lean) |
| 8 | Extra prime powers after division | [`after_division_crossing`](lean/IndexCrossing.lean), [`index_deep_prior`](lean/IndexDeepCredit.lean), [`verified_cross`](lean/CertifiedEstimate.lean) |
| 9 | One small column | [`starPoint_isRoot`](lean/StarPrice.lean), [`starResidual_sample`](lean/StarAlignOrbit.lean), [`star_bounds`](lean/StarPriceVerified.lean) |
| 10 | The upper bound at the two embeddings | [`divergent_gate_uniform`](lean/JetNegativeUniform.lean), [`verified_arch`](lean/ArchVerified.lean) |
| 10.4 | Pairing rows with omitted columns | [`joint_mixed`](lean/StrongOverlapPacking.lean), [`joint_overlap_debit`](lean/StrongOverlapPair.lean), [`joint_dense_saving`](lean/StrongOverlapPairDense.lean), [`joint_verified_base`](lean/StrongOverlapPairBase.lean) |
| 11 | Finite sums, numerical margin and contradiction | [`verified_rows`](lean/Mass.lean), [`split_mass_lock`](lean/SampleSplitReceipt.lean), [`margin`](lean/Spacing.lean), [`no_exceptional_of_estimates`](lean/MinorGoal.lean) |
| 1 | Transfer to the stated rational exponent | [`all_at_test_exponent`](lean/CertifiedEstimate.lean), [`exponent_bound`](lean/Solution.lean), [`all_numerators`](lean/Solution.lean) |

Two proof choices differ from the exposition. For qualitative irrationality, Lean invokes the single-form argument through [`ReciprocalDensity.exponent_bound`](lean/DensityBound.lean). This auxiliary result in the current development gives a bound of $2.761370080160103797$, improving on the $2.761839125$ from the December 15 paper. Only its irrationality conclusion is used at this step. Section 3 of the paper uses its two cleared rows. For the divergent Taylor series in Section 10, Lean iterates finite truncations in [JetGateEval.lean](lean/JetGateEval.lean) where the paper uses a maximum principle.

### The last numerical interval

The main proof uses $10^{13}\mathcal E<-11$, which suffices for the contradiction. The sharper interval printed in Section 11 can be checked separately. After building Solution, save the following as `NumericalEnclosure.lean` in the Lean project and run `lake env lean NumericalEnclosure.lean`.

```lean
module

public import Spacing

@[expose] public section

/- Independent endpoint arithmetic check of the last displayed interval in Section 11. -/
open FibonacciSpacing.Numeric
namespace ReciprocalFibonacci
set_option maxRecDepth 8000
set_option maxHeartbeats 6000000

theorem reported_energy :
    ν = 2759638997 / 10^9 ∧
    massIncl = 924304336794835 / 10^16 + 2664268638616374125576710 / 10^30 ∧
    -26 < 10^13 * energy massIncl ∧ 10^13 * energy massIncl < -25 := by
  decide +kernel

#print axioms reported_energy
end ReciprocalFibonacci
```

## Sources and licenses

[formalization.yaml](lean/formalization.yaml) records the mathematical sources, earlier formalizations, proof choices and assistance with the project. The seven files in [FibonacciBound](lean/FibonacciBound) come from [the earlier development](https://github.com/Mattie/math/tree/027fe4eef62c0a1b2e86c59fbcd5fadde2acf424/preprints/An-irrationality-exponent-bound-for-the-reciprocal-Fibonacci-constant-December-15-2026/lean/FibonacciBound). The port updates a Mathlib lemma name in [Series.lean](lean/FibonacciBound/Series.lean).

[CauchyBinet.lean](lean/CauchyBinet.lean) adapts the imports and module visibility of [OpenAI's Cauchy–Binet proof](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/Probability/SpanningForest/CauchyBinet.lean). That file is covered by [Apache 2.0](lean/LICENSE-OAI). The [MIT license](LICENSE) covers the author's work.
