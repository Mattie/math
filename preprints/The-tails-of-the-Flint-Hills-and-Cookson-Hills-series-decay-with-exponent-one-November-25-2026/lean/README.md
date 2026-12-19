# Flint Hills and Cookson Hills tails

Each series converges, and its tail from **N inclusive** is bounded below by
`c N^(-1-ε)` and above by `C N^(-1+ε)`. For each positive ε the constants
are positive and work for every integer N ≥ 1.

The general result treats the summand `n^(-s) |sin(π(nα − β))|^(-t)`.
It assumes that α is irrational with irrationality exponent two, β is rational,
t > 0 and s > max(1,t). The exponent is max(1,t) − s.

| Paper | Lean declaration in [Tail.lean](SmallDivisors/Tail.lean) |
| --- | --- |
| Theorem 1 | `SmallDivisors.sine_hasTwoSidedTail_of_irrationalityExponent_eq_two` |
| Corollary 2, sine | `SmallDivisors.flint_hills_tail` |
| Corollary 2, cosine | `SmallDivisors.cookson_hills_tail` |

[Challenge.lean](Challenge.lean) imports only Mathlib. It states the three
obligations and defines the exponent using reduced rational approximants.
[Solution.lean](Solution.lean) imports the proofs independently.

The statements correspond to Theorem 1 and Corollary 2 of the
[November 25 paper](https://github.com/Mattie/math/blob/ed78fe95c726511b5b4f581e40cea9bd7495d8e7/preprints/The-tails-of-the-Flint-Hills-and-Cookson-Hills-series-decay-with-exponent-one-November-25-2026/paper.pdf). This project ports the
[earlier formalization](https://github.com/Mattie/math/tree/ed78fe95c726511b5b4f581e40cea9bd7495d8e7/formalizations/FlintCooksonHills).
Its proof of the reciprocal π estimate uses the integer-power result
from [the period formalization](https://palomar-registry.org/entry?id=PALOMAR-2026-12-18-000092&version=1).

## How the π input works

[PiPowers.lean](PiPowers.lean) applies OpenAI’s curve-period approximation
theorem to each nonzero integer power of π. For the two series,
[PiFrequency.lean](SmallDivisors/PiFrequency.lean) takes the power −1.
[Frequent.lean](SmallDivisors/Frequent.lean) shows that a supremum equal
to two rules out arbitrarily large denominators at any higher exponent.
It gives the required lower bound even when fractions are unreduced.
The rational-shift theorem keeps the original reduced-fraction hypothesis.
The two corollaries use β = 0 and β = 1/2 and s = 3, t = 2.

## Build and compare

Use Lean 4.37.0 and the included dependency manifest. Run the following
in the directory containing `lakefile.toml`.

```console
lake exe cache get
lake build +Challenge +Solution +Audit
```

[Audit.lean](Audit.lean) inspects the propositions and their axioms,
tests nonzero phase 1/3 for t = 1/2, 1 and 2, and checks positivity at N = 1.

Use a fresh copy with no `.lake` directory for sandboxed Comparator.
Run as a non-root Linux user with Bubblewrap installed and network access
for dependency resolution.

```console
lake comparator --config comparator.json --json
```

The three `sorry` proofs in the challenge mark the statements to be checked.
The allowed axioms are `propext`, `Quot.sound` and `Classical.choice`.
See [formalization.yaml](formalization.yaml) for the statement mapping and
[NOTICE](NOTICE) for the sources, changes and licenses.
