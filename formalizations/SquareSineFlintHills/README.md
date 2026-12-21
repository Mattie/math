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
formalized in [SmallDivisors/Tail.lean](SmallDivisors/Tail.lean).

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
[registered tails formalization, version 1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-20-000151&version=1)
at [commit 2d8ee5b](https://github.com/Mattie/math/tree/2d8ee5b1ae3575d900721c6b472e0fb4443fe46c/preprints/The-tails-of-the-Flint-Hills-and-Cookson-Hills-series-decay-with-exponent-one-November-25-2026/lean).
The arithmetic input there uses OpenAI's curve-period approximation theorem
at power $-1$. The nonvanishing argument follows the proof of
[sin_nat_ne_zero](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/NumberTheory/PiExponent/Analysis/FlintSine.lean).
See [NOTICE](NOTICE) for licensing and [formalization.yaml](formalization.yaml)
for provenance and automation.

## Verification

Use Lean 4.37.0 with the committed Lake manifest. From the project root run

~~~sh
lake exe cache get
lake build +Challenge +Solution +Audit
~~~

For sandboxed Comparator use a fresh copy on Linux as a non-root user with
Bubblewrap installed and access to the pinned dependencies.

~~~sh
lake comparator --config comparator.json --json
~~~

The Challenge's single placeholder states the target independently.
Comparator checks the declaration in Solution against it. The permitted
axioms are propext, Classical.choice and Quot.sound.
