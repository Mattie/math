# Verifying the integral classifications

The [paper](paper.pdf) proves the bounds for large exponents. Run the [finite checks](README.md#reproduce-the-finite-parts) to cover the remaining ranges. The [Lean project](lean/formalization.yaml) proves both theorems, including the finite ranges.

## What to compare

| Calculation | Expected result |
| --- | --- |
| [First family](checks/finite.txt) | Of 146,388 pairs tested with the beta bounds, six need direct error comparisons. The four qualifying pairs are (1,2), (2,0), (3,2) and (4,4). |
| [Square-root family](checks/wallis.txt) | Among 4,851 positive pairs of degree below 100, only (1,1) requires the final evaluation. It gives 4. |
| [Second implementation](checks/independent.txt) | The block calculation leaves 4,462 degrees. The same four pairs qualify, and the square-root calculation again gives only (1,1). |

The programs use assertions. Keep Python optimization disabled. Both implementations use mathematical bounds from the paper. Agreement tests the calculations and does not independently prove those bounds.

## Lean

The [local build record](evidence/build.json) lists the checked sources. Lake built the solution and challenge with Lean 4.37.0 on Linux. The [verification file](lean/Verify.lean) applies each theorem to the corresponding [challenge statement](lean/Challenge.lean) and prints its axioms. The [output](evidence/axioms.txt) contains only `propext`, `Classical.choice` and `Quot.sound`.

NanoDa replayed the [exported proof](evidence/build.json) and accepted all 172,024 declarations. The solution hash was unchanged after replay. Lean’s sandboxed Comparator accepted the six statements, checked their axioms and replayed the solution with the default kernel. In verified mode, con-ron accepted all 169,456 top-level declarations in the same export. NanoDa also counts 1,338 constructors and 1,230 recursors. These checks were run locally.

With elan installed, run the following commands from this directory. The generated arithmetic proofs can take considerable time and memory to compile. The Linux rebuild used three workers.

~~~sh
cd lean
lake exe cache get
LEAN_NUM_THREADS=3 lake build Solution Challenge
lake env lean -DwarningAsError=true Verify.lean
~~~

The [toolchain](lean/lean-toolchain) and [manifest](lean/lake-manifest.json) pin Lean and its dependencies. The six targets are listed in the [Comparator configuration](lean/comparator.json). Only the challenge contains proof placeholders. The solution does not import it.

* [SpecCheck.admissible](lean/review/spec/Claim.lean) characterizes the exponent pairs with constant remainder by divisibility of 2A−B by 4 in the integers.
* [SpecCheck.first](lean/Solution.lean) identifies the reduced rational by the quotient integral and gives the four rows at or below the threshold, including B = 0. It proves the strict exponential bound for A+B ≥ 4,000,000.
* [SpecCheck.minimizer](lean/Solution.lean) proves that equality with the score of 22/7 occurs precisely at (4,4), and every other score is larger.
* [SpecCheck.convergents](lean/Solution.lean) gives both directions of the assertion in the title.
* [SpecCheck.second](lean/Solution.lean) gives the square-root integral, the value 4 at (1,1), the classification, the strict lower bound and the exclusion of all regular convergents.
* [SpecCheck.claim](lean/review/spec/Claim.lean) gives the additional eventual bound exp((A+B)/12) for A ≥ 0 and B > 0.

The [finite proof](lean/classify/Complete.lean) joins a recurrence below 6,300 to interval certificates through 3,999,999. For degrees 400 through 6,299, [the arithmetic check](lean/classify/Small.lean) groups numerators into products modulo a common denominator. [The soundness proof](lean/classify/Sound.lean) shows why each product bound suffices for every factor in its group. The [prime estimate](lean/classify/prime/Interval.lean) uses weighted logarithms of factorials in the tradition of Diamond's elementary Chebyshev bounds. It proves the interval estimate needed here directly. The intermediate counts from the Python programs are specific to those implementations.

## File integrity

Before rebuilding, run `sha256sum -c SHA256SUMS` in this directory with GNU coreutils. The [manifest](SHA256SUMS) identifies the distributed files. A local TeX build can produce a different PDF byte sequence.
