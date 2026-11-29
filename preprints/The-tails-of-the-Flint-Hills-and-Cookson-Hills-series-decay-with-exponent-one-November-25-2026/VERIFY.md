# Lean verification

The formalization belongs to the existing [Flint–Cookson package](../../formalizations/FlintCooksonHills).
It uses the package lock for Lean 4.34.1 and Mathlib revision
`d13f23b723b8a846827a245b89c10fc7d3f11612`.

From the repository root, run:

```console
cd formalizations/FlintCooksonHills
lake build +SmallDivisors.Tail
```

| Paper statement | Lean declaration |
| --- | --- |
| Theorem 1, general rational-shift estimate | [`SmallDivisors.sine_hasTwoSidedTail_of_irrationalityExponent_eq_two`](../../formalizations/FlintCooksonHills/SmallDivisors/Tail.lean) |
| Corollary 2, Flint Hills | [`SmallDivisors.flint_hills_tail`](../../formalizations/FlintCooksonHills/SmallDivisors/Tail.lean) |
| Corollary 2, Cookson Hills | [`SmallDivisors.cookson_hills_tail`](../../formalizations/FlintCooksonHills/SmallDivisors/Tail.lean) |

[`HasTwoSidedTail`](../../formalizations/FlintCooksonHills/SmallDivisors/TailTransfer.lean)
states summability from index one and the two explicit power inequalities
for every positive slack and cutoff. Its `N + k` indexing includes the term
at the cutoff. The inequalities are the explicit meaning of the paper's
$N^{e+o(1)}$ notation.

The analytic proof uses [rational-phase and sine comparisons](../../formalizations/FlintCooksonHills/SmallDivisors/TailBasic.lean),
[an upper spacing estimate](../../formalizations/FlintCooksonHills/SmallDivisors/TailUpper.lean), and [a lower rational-grid estimate](../../formalizations/FlintCooksonHills/SmallDivisors/TailLower.lean).
[The exponent bridge](../../formalizations/FlintCooksonHills/SmallDivisors/TailExponent.lean)
converts the irrationality-exponent statement to the uniform small-divisor
bound and transports the supplied estimate for pi to its reciprocal.
The final observation about an exact $O(1/N)$ upper bound is separate from
the three formalized statements.

All six new modules compiled locally with warnings treated as errors.
The axiom audit for each of the three declarations returned
`propext`, `Classical.choice`, and `Quot.sound`. A separate source
check instantiated the general theorem with a nonzero rational phase
and divisor powers below, at, and above one.

The [independent challenge](../../verification/isolated-flint-cookson-tails/Challenge.lean)
states the three targets using independently written definitions. The local
isolated Comparator run rebuilt all six candidate source modules, compared
all three targets, and reported acceptance by its Lean and Nanoda checkers.
The retained solution export contains all three theorem
bodies and exactly the three permitted axioms. Nanoda 0.4.32, revision
`0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929`, independently checked
118,382 declarations in those bytes with no errors. The retained export
has SHA-256
`8116952ee7a62990c6f163ee5547252dd7f228d4e7561ee2f052745e4c88d4ae`.
The standalone stock Lean 4.34.1 reader accepted the same bytes,
checking 118,379 declarations. Its count differs by three because it
regenerates the quotient primitives. Both independent replays exited
successfully. The export is retained locally.

## GitHub-hosted verification

[Run 46203445198, attempt 1](https://github.com/Mattie/math/actions/runs/46203445198)
rebuilt all six tail modules in an isolated Ubuntu runner using the frozen
sources at commit [7ad1717](https://github.com/Mattie/math/commit/7ad171791ad2278c182ca13fa4a355312668d1b0).
Comparator matched all three target statements, and the Lean default kernel
and Nanoda accepted the solution under the three-axiom policy above. The
isolation and valid-proof controls passed. The changed-statement,
forbidden-axiom, and imported-admission controls were rejected as intended.

The audit checked all 880 frozen inputs, the generated Lake configuration,
the pinned dependency revisions, and all 63 command-log hashes. The
[GitHub Actions evidence archive](https://github.com/Mattie/math/actions/runs/46203445198/artifacts/15288467195)
matched GitHub's recorded SHA-256
`544a1b59911339ed3905eeac15db15f2ed87d5ba0daa0541d2e1a42f20231ba7`.
Archive download requires GitHub sign-in, and the listing expires on
February 26, 2027. The hosted run used the official pinned Mathlib
dependency cache. It retained source verification evidence and logs.
The standalone export described above comes from the local run.
