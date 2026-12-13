# The irrationality exponents of powers of π, affine logarithms and even zeta values are 2

Let $\mu(t)$ be the supremum of the real numbers $w$ for which infinitely many positive integers $q$ admit an integer $p$ with $0<|t-p/q|<q^{-w}$. Applying [OpenAI’s curve-period theorem][law] gives

$$
\mu(\pi^n)=\mu(a\log x+b)=\mu(\zeta(2m))=2,
$$

where $n$ is a nonzero integer, $m$ is a positive integer, and $a,b,x$ are real algebraic numbers with $a\ne0$, $x>0$ and $x\ne1$. Here $\log$ denotes the natural logarithm. Taking $a=1$ and $b=0$ gives the logarithm statement.

For example, $\pi^2$, $\pi^3$, $\log 2+\sqrt[3]{2}$ and $\zeta(2)$ all have exponent two. See [earlier papers and related results](RELATED.md) for the previous bounds and exact values.

## Proof

Let $F$ be the field generated over the algebraic numbers by iterated integrals of regular algebraic one-forms on smooth affine curves over the algebraic numbers, along piecewise $C^1$ paths with algebraic endpoints. OpenAI proves that every irrational real element of $F$ has exponent two. We verify membership and irrationality for each family.

**Powers of π.** Integrating $dt/t$ along the upper unit semicircle from $1$ to $-1$ gives $i\pi$. Hence $\pi\in F$. A positive power of $\pi$ cannot be rational, since that would make $\pi$ algebraic. Taking reciprocals preserves membership and irrationality. [OpenAI’s membership proof][log]

**Logarithms.** Integrating $dt/t$ from $1$ to $x$ gives $\log x\in F$. If $\log x$ were algebraic, the Lindemann–Weierstrass theorem would make $x=\exp(\log x)$ transcendental, since $\log x\ne0$. Thus $a\log x+b$ is a transcendental real element of $F$. Indeed, an algebraic value would give an algebraic logarithm upon subtracting $b$ and dividing by $a$.

**Even zeta values.** For $k\ge1$, [Euler’s formula][euler] expresses $\zeta(2k)$ as a rational multiple of $\pi^{2k}$. The multiple is nonzero because the defining series is positive. The power argument applies.

## Lean formalization

The proofs use [OpenAI’s December release][release]. OpenAI proved the general curve-period theorem and supplied the formal Lindemann–Weierstrass input. This note gives the specializations above.

| Lean file | Statements |
|---|---|
| [Specialization.lean](Specialization.lean) | Positive powers of π, π² and ζ(2) |
| [ElementaryPeriods.lean](ElementaryPeriods.lean) | Nonzero integer powers of π, logarithms, affine logarithms and all even zeta values |

The zeta statements use the real part of Mathlib’s complex Riemann zeta function. The proofs justify the identification with the real value. Comparator matched all seven corollaries and the upstream theorem, and Lean’s kernel accepted both solutions. [Verification record](RESULTS.md) · [Reproduction instructions](VERIFY.md)

OpenAI Astra assisted with the Lean formalization and this note.

[law]: https://github.com/openai/math/blob/2c4c41bc28c6b9ea621a8ca587988cfff55c269c/lean/OAI/NumberTheory/Transcendence/CurvePeriods/ApproximationAndSubspace.lean#L19-L64
[log]: https://github.com/openai/math/blob/2c4c41bc28c6b9ea621a8ca587988cfff55c269c/lean/OAI/NumberTheory/Transcendence/Curves/PeriodBasic.lean#L194-L203
[euler]: https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/NumberTheory/LSeries/HurwitzZetaValues.lean#L206-L216
[release]: https://github.com/openai/math/blob/2c4c41bc28c6b9ea621a8ca587988cfff55c269c/lean/docs/382.md
