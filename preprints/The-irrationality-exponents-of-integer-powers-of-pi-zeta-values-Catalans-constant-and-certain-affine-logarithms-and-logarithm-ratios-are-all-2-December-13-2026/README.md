# The irrationality exponents of integer powers of π, ζ(2), ζ(3), …, Catalan’s constant, and certain affine logarithms and logarithm ratios are all 2

Ryan Matthew Casper · December 13, 2026 · Revised December 14, 2026

[Read the paper](paper.pdf) · [LaTeX source](build/paper.tex) · [Citation](CITATION.cff)

The irrationality exponent of each of log 2 and log 3 is two. What about their quotient? Knowing the two exponents alone does not settle the question. For instance, log 2 and log 4 also have exponent two, but their quotient is rational.

We apply [OpenAI’s curve-period theorem](https://github.com/openai/math/blob/2c4c41bc28c6b9ea621a8ca587988cfff55c269c/lean/docs/382.md) to the quotient itself. Theorem 1 gives exponent two for

- every nonzero integer power of π,
- a log x + b for real algebraic a, b and x with a ≠ 0, x > 0 and x ≠ 1,
- log x / log y for multiplicatively independent real algebraic x, y > 1,
- ζ(n) for every integer n ≥ 2, and
- Catalan’s constant.

Proposition 2 puts Liₛ(ξ) in the field of curve periods for every integer s ≥ 2 and algebraic ξ with 0 < |ξ| ≤ 1. Taking ξ = 1 gives the zeta values. Subtracting the two dilogarithm series at i and −i isolates the odd terms that give Catalan’s constant.

The [verification note](VERIFY.md) describes the Lean proofs, the port to Lean 4.35 and the independent checks of the twelve theorem statements and their proofs.

## Rebuild

With Tectonic 0.15.0 and its bundle cached, run the following from this directory in a POSIX shell.

```sh
SOURCE_DATE_EPOCH=1797206400 tectonic --only-cached --outdir . build/paper.tex
```

The [manifest](package-manifest.json) records SHA-256 hashes of the distributed files.
