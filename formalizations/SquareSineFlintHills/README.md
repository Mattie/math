# The square-sine limit from Flint Hills convergence

Ryan Matthew Casper · December 20, 2026

[MathOverflow 83550](https://mathoverflow.net/questions/83550) asks about the
limit of $n^2|\sin n|$. For natural numbers $n$ and angles in radians, the
answer is **positive infinity**. For every real $B$, there is an $N$ such
that $n^2|\sin n|\ge B$ for every natural $n\ge N$.

[Challenge](Challenge.lean) · [Proof](Solution.lean) · [Axiom check](Audit.lean)

## A deduction from the Flint Hills series

The difficulty comes from integers exceptionally close to multiples of
$\pi$. A single sufficiently close approach makes $|\sin n|$ small.
The summability of the Flint Hills series controls all such approaches
at once. We use the convergence part of Corollary 2 of the
[Flint Hills and Cookson Hills paper](https://github.com/Mattie/math/blob/ed78fe95c726511b5b4f581e40cea9bd7495d8e7/preprints/The-tails-of-the-Flint-Hills-and-Cookson-Hills-series-decay-with-exponent-one-November-25-2026/paper.pdf),
formalized in [SmallDivisors/Tail.lean](https://github.com/Mattie/math/blob/2d8ee5b1ae3575d900721c6b472e0fb4443fe46c/preprints/The-tails-of-the-Flint-Hills-and-Cookson-Hills-series-decay-with-exponent-one-November-25-2026/lean/SmallDivisors/Tail.lean).

For $n\ge1$ the term $a_n=1/(n^3\sin^2 n)$ has a positive denominator.
Indeed, if $\sin n=0$, then $n=k\pi$ for some integer $k$. The case $k=0$
contradicts $n>0$, and otherwise $\pi=n/k$ would be rational.
The nonvanishing argument matters in Lean, where division by zero returns zero.

Since $\sum_{n=1}^\infty a_n$ converges, eventually $a_n<1$. Therefore

$$
(n^2|\sin n|)^2=n\,(n^3\sin^2 n)>n.
$$

For any $B$, also take $n\ge B^2$. Nonnegativity gives
$n^2|\sin n|\ge |B|\ge B$. This proves the asserted limit, including
negative thresholds. In Lean the series starts at $1+k$ with $k$ natural,
so the proof uses $k=n-1$ after imposing $n\ge1$.

## Sources and scope

The mathematical conclusion is known. [George Lowther's answer](https://math.stackexchange.com/a/20609)
treats the equivalent signed reciprocal limit. Our
[earlier Lean 4.33.1 proof](https://github.com/Mattie/math/tree/9b23b3b8193175e35116bf1f39c344bdc870ef79/formalizations/SquareSine)
uses a Diophantine lower bound, OpenAI's work on the irrationality
exponent of $\pi$, and adaptations by the Cookson contributors.
The present proof gives the same conclusion as a corollary of convergence.
It uses only the summability component of the stronger tail estimate.

The 962 supporting Lean files come from the
[registered tails formalization, version 1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000151)
at [commit 2d8ee5b](https://github.com/Mattie/math/tree/2d8ee5b1ae3575d900721c6b472e0fb4443fe46c/preprints/The-tails-of-the-Flint-Hills-and-Cookson-Hills-series-decay-with-exponent-one-November-25-2026/lean).
The arithmetic input there uses OpenAI's curve-period approximation theorem
at power $-1$. The nonvanishing argument follows the proof of
[sin_nat_ne_zero](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/NumberTheory/PiExponent/Analysis/FlintSine.lean).
Ryan Matthew Casper’s original contributions use the [MIT license](LICENSE).
The nonvanishing argument adapts the linked OpenAI proof for this limit
under [Apache 2.0](LICENSE.OpenAI). The [upstream notices](https://github.com/Mattie/math/blob/2d8ee5b1ae3575d900721c6b472e0fb4443fe46c/preprints/The-tails-of-the-Flint-Hills-and-Cookson-Hills-series-decay-with-exponent-one-November-25-2026/lean/NOTICE)
cover the supporting library.

## Verification

[Local Comparator verdict](comparator-result.json) · Lean 4.37.0

Sandboxed Comparator accepted the exact statement, permitted axioms and Lean
kernel replay from exports. We compiled Challenge, Solution and Audit using
cached objects for 962 supporting files. The Palomar registration covers
the supporting tail theorem. The square-sine check was local.

To reproduce from the repository root, use a disposable directory and a
clone containing the pinned commit. The archive supplies the library without
duplicating its 962 files here.

~~~sh
set -eu
work=$(mktemp -d)
git -c core.autocrlf=false archive 2d8ee5b1ae3575d900721c6b472e0fb4443fe46c:preprints/The-tails-of-the-Flint-Hills-and-Cookson-Hills-series-decay-with-exponent-one-November-25-2026/lean OAI PiPowers.lean SmallDivisors > "$work/library.tar"
tar -xf "$work/library.tar" -C "$work"
cp formalizations/SquareSineFlintHills/* "$work/"
cd "$work"
lake exe cache get
lake build +Challenge +Solution +Audit
~~~

For a fresh sandboxed check on Linux with Bubblewrap, run
`lake comparator --config comparator.json --json` as a non-root user
in the assembled project. The placeholder in Challenge states the target.
Solution proves it using only propext, Classical.choice and Quot.sound.
