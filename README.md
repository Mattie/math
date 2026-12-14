# Irrationality exponents of curve periods

[Paper, Theorem 1](https://github.com/Mattie/math/blob/45fc2fdf7059d7a950086df8a44d4e5bb0940c90/preprints/The-irrationality-exponents-of-integer-powers-of-pi-zeta-values-Catalans-constant-and-certain-affine-logarithms-and-logarithm-ratios-are-all-2-December-13-2026/paper.pdf) · [Statements](Challenge.lean) · [Proof imports](Solution.lean) · [Comparison targets](comparator-periods.json)

We apply [OpenAI’s curve-period theorem](https://github.com/openai/math/blob/2c4c41bc28c6b9ea621a8ca587988cfff55c269c/lean/docs/382.md) to five families of real numbers. The twelve Lean statements include special cases.

| Part | Numbers of irrationality exponent two | Proofs |
| --- | --- | --- |
| i | Nonzero integer powers of π | [Positive powers and π²](Specialization.lean), [integer powers](ElementaryPeriods.lean) |
| ii | a log x + b for real algebraic a, b, x with a ≠ 0, x > 0 and x ≠ 1 | [Affine and unshifted logarithms](ElementaryPeriods.lean) |
| iii | log x / log y for multiplicatively independent real algebraic x, y > 1 | [Ratios and log 2 / log 3](LogRatio.lean) |
| iv | ζ(n) for every integer n ≥ 2 | [ζ(2)](Specialization.lean), [even](ElementaryPeriods.lean), [odd and general](Zeta.lean) |
| v | Catalan’s constant | [Dilogarithms](CatalanPath.lean), [alternating series](CatalanPeriod.lean) |

[PathZeta](PathZeta.lean) uses OpenAI’s straight-path formula. OpenAI’s Hoffman theorem supplies odd zeta irrationality, and its determinant proof supplies Catalan irrationality. The files under OAI and PrimeNumberTheoremAnd retain the original module paths. See [NOTICE](NOTICE) for sources and changes.

## Build

Install Lean 4.35.0 through elan. From this directory run

~~~sh
lake exe cache get
lake build Challenge Solution
~~~

Challenge imports only Mathlib and contains twelve intentional statement placeholders. Solution imports the proofs independently. Building alone does not compare them. The [Palomar workflow](.github/workflows/palomar-preflight.yml) runs full mechanical verification on a push to the release branch. Its report is separate from registration.

[Apache License 2.0](LICENSE)
