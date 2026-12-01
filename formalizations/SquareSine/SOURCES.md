# Native Lean sources

`SquareSine.limit` applies `JetConditionalLimit` to the homogeneous-quotient theorem supplied by `PinnedH1`. The two sides meet at the last reduction's hypothesis `H1`.

| Source | Role in the proof |
| --- | --- |
| `SquareSine.lean` | States the unconditional sine limit and applies the two branches. |
| `JetConditionalLimit.lean` | Applies the reductions in reverse order, supplying the nine proofs in `PinProofs.lean` and leaving only homogeneous quotient surjectivity as an input. |
| `PinProofs.lean` | Collects the sine chord and finite-range estimates, parameter and approximation selection, determinant rank loss, matrix and degree transfers, and interpolation and congruence proofs. |
| `OMAStatements/S_mo_83550.lean` | Preserves the catalogue's literal proposition. The upstream placeholder proof supplies only a type through `type_of%`. |
| `OMAReductions/R_mo_83550_R1.lean` | Derives divergence from a fixed-exponent lower bound on the distance to an integer and the periodic sine chord estimate. |
| `OMAReductions/R_mo_83550_R1_H1_R1.lean` | Turns an eventual Diophantine estimate into a bound valid for all positive indices by treating the finite initial range. |
| `OMAReductions/R_mo_83550_R1_H1_R1_H1_R1.lean` | Uses the parameter choice, approximation selection, matrix independence, and rank loss to obtain the eventual estimate. |
| `OMAReductions/R_mo_83550_R1_H1_R1_H1_R1_H3_R1.lean` | Derives matrix independence from weighted interpolation for the full formal logarithm and its truncation. |
| `OMAReductions/R_mo_83550_R1_H1_R1_H1_R1_H3_R1_H1_R1.lean` | Obtains weighted interpolation from one fixed chart at arbitrarily large powers and the pullback degree bound. |
| `OMAReductions/R_mo_83550_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.lean` | Obtains the fixed-chart interpolation from homogeneous quotient surjectivity, ordinary simultaneous interpolation, and coefficient congruence. |
| `HomogeneousPullback.lean` | Pulls a homogeneous section back to a polynomial of controlled weight and tracks the scalar from the change of frame. |
| `JetQuotient.lean` | Identifies the product ideal and converts surjectivity of jet restriction into the required homogeneous representatives. |
| `PinnedH1Inputs.lean` | Converts the numerical parameters and a fixed geometric chart to the last reduction's exact hypothesis `H1`. |
| `PinnedH1.lean` | Supplies that chart using the weighted geometry and eventual jet restriction theorem in the ported OAI library. |
| `NativeAudit.lean` | Checks the literal limit type and enforces the exact axiom lists for the limit and `MO83550.PinnedEndpoint.h1`. |

`scripts/build_native.py` provides a bounded source build after `lake exe cache get` and requires Python 3.9 or later. Run it with `lake env python3 -I -X utf8 scripts/build_native.py --jobs 3` from this directory. It compiles the required Lean modules in import order and writes their `.olean` files to Lake's library directory. The audit and kernel commands use the same Lake environment.

## Upstream sources and attribution

`scripts/prepare_oai.py` copies the 829 OAI modules in `SquareSine`'s import closure from the rational-logarithms project in this repository. Its OAI files match repository commit `0cfe10002ea95c45721b93d18bffbe2c3bbbcbbd`. The OAI library there is OpenAI's PiExponent development, used here for the weighted curve inequality, ampleness, jet restriction, and homogeneous section bounds. `backport/oai-upstream.sha256` identifies the inputs, `backport/oai-lean-4.33.1.patch` contains the changes to 84 files for the older pin, and `backport/oai-backport.sha256` identifies the generated files. The preparation script copies the upstream Apache 2.0 license into the generated tree and preserves the source notices. [Repository sources](../../preprints/The-irrationality-exponent-of-positive-rational-logarithms-is-2-October-7-2026/lean/OAI/) · [OpenAI source at `adc7f124`](https://github.com/openai/math/tree/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/NumberTheory/PiExponent) · [Apache 2.0 license](../../preprints/The-irrationality-exponent-of-positive-rational-logarithms-is-2-October-7-2026/lean/OAI/LICENSE)

The native adapters and the assembled reduction proofs retain their individual attribution. The determinant route adapts OpenAI's irrationality-exponent proof. The Cookson contributors supplied earlier reductions of that argument, including the parameter and selection steps and the rank dichotomy. The rank loss proof uses the public analytic candidate by `ptc-prover-bot`. The statement is the Left to Solve formalization of MathOverflow #83550, credited to `Dugongue`. [OpenAI source cited by the adapters](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/NumberTheory/PiExponent) · [Cookson reduction](https://github.com/lefttosolve2/open-math-agents/pull/12670) · [Parameters](https://github.com/lefttosolve2/open-math-agents/pull/16441) · [Selection](https://github.com/lefttosolve2/open-math-agents/pull/16378) · [Rank reduction](https://github.com/lefttosolve2/open-math-agents/pull/16640) · [Analytic candidate](https://github.com/lefttosolve2/open-math-agents/pull/119838) · [Catalogue statement](https://github.com/lefttosolve2/open-math-agents/blob/803ab608fcb82140c058e750d362d40a632e494a/statements/mo-83550.lean) · [MathOverflow question](https://mathoverflow.net/questions/83550)
