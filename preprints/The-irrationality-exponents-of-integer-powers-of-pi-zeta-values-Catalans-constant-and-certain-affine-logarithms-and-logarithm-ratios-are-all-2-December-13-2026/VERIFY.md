# Lean formalization and verification

## From one path to two series

In [Proposition 2](paper.pdf#page=3) we use the same straight path for every weight s ≥ 2. Our lemma `pathLi_mem_periodField` puts the negative of its regularized coefficient in the field of curve periods. OpenAI’s [series identity](https://github.com/openai/math/blob/2c4c41bc28c6b9ea621a8ca587988cfff55c269c/lean/OAI/NumberTheory/Transcendence/MixedTate/Dirichlet/Li.lean#L127-L147) identifies that number with Liₛ(ξ) when the word begins with s − 1 zeros. These two lemmas together give the proposition. It makes no assertion about the irrationality of an arbitrary polylogarithm.

At ξ = 1 we identify the series with the complex zeta value and use conjugation to show that the value is real. For each odd argument at least three, one coordinate of OpenAI’s Hoffman independence theorem supplies transcendence.

For Catalan’s constant we subtract the series at i and −i. In Lean we show that the omitted even terms are zero, reindex by m ↦ 2m + 1 and divide by 2i. We then identify this complex sum with the image of the real alternating sum in OpenAI’s determinant theorem. This lets us use that theorem directly for irrationality.

## What we built

An earlier plan listed 3,669 support modules across two overlapping dependency lists. Using the straight path for membership and separate irrationality proofs let us dispense with the general independence argument for Dirichlet values. The final build used 1,528 support modules. The larger number counts planned files and gives no timing comparison.

Of these 1,528 modules, 1,517 came from [OpenAI’s Lean sources](https://github.com/openai/math/tree/2c4c41bc28c6b9ea621a8ca587988cfff55c269c/lean/OAI), ten from its PrimeNumberTheoremAnd patch and one was our own helper. We changed 523 upstream files for Lean 4.35. For example, a proof about sign variations unfolded the definition of `coeffList`, which was private to its Mathlib module. We used the polynomial’s degree to prove it was nonzero and then applied `coeffList_of_ne_zero`.

Seven proof modules and the two entry points, Challenge and Solution, brought the total to 1,537.

## What we checked

Comparator compared the twelve declarations below with the challenge statements. Its Lean 4.36 default kernel accepted the solution exported from Lean 4.35. Each axiom report listed only `propext`, `Classical.choice` and `Quot.sound`.

The independent checkers con-ron and Nanoda also accepted the solution. Con-ron verified 166,553 declarations. Nanoda counted 171,492, including 2,576 constructors and 2,363 recursors separately.

A second machine rebuilt all 1,537 modules from scratch with cached Mathlib dependencies. Both exports matched the checked files byte for byte. We ran the checkers on the first exports only. The SHA-256 digests identify the exact files covered by these checks.

| Export | SHA-256 |
| --- | --- |
| Challenge | `bbd464b68dddd686bdd8693bc556af67844d1fbb5b217b0ab970c3b2e2e54f30` |
| Solution | `667b873eb516d3b75090380e8cc5acc2fa5ffa9eccbb7cd5aaeafa1f2f16a218` |

## The twelve declarations

Theorem 1 groups the results by family. The checked statements include special cases and separate parity results. Proposition 2 combines the two lemmas above and has no separate Comparator target.

```text
CurvePeriodReplay.pi_pow_exponent
CurvePeriodReplay.pi_squared_exponent
CurvePeriodReplay.zeta_two_exponent
CurvePeriodReplay.pi_zpow_exponent
CurvePeriodReplay.log_exponent
CurvePeriodReplay.affine_log_exponent
CurvePeriodReplay.zeta_even_exponent
CurvePeriodReplay.log_ratio_exponent
CurvePeriodReplay.log_two_div_log_three_exponent
CurvePeriodReplay.zeta_exponent
CurvePeriodReplay.zeta_odd_exponent
CurvePeriodReplay.catalan_exponent
```
