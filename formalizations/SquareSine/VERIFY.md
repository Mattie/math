# Verify the square-sine limit

## Recorded results

| Check | Result for this package |
| --- | --- |
| Catalogue statement and site tree | The local stock checker accepted all 357 files. The archive audit matched their source digests and closed all 136 reductions with 221 terminal proofs. |
| Native source reproduction | Preparing the clean review checkout reproduced all 829 older-pin OAI source digests. |
| Endpoint against the prebuilt proof dependencies | Lean 4.33.1 compiled the exact wrapper, leanchecker exited zero, and the axiom audit passed. The run later stopped at a broken output pipe. [Original receipt](../../verification/isolated-square-sine/evidence/interrupted-export/receipt.json) · [Axiom output](../../verification/isolated-square-sine/evidence/interrupted-export/logs/source-axioms.log) |
| Native checkpoint against archived dependencies | The endpoint and geometric input passed kernel replay. All six reusable-declaration checks passed. The Windows and Linux runs produced the same endpoint object hash. [Native receipt](evidence/native-checkpoint.json) |
| Clean native rebuild | Fresh reproduction in progress. |
| Independent native export, comparator and Nanoda | Passed on the complete theorem dependency closure. Stock Lean and Nanoda replayed the same 1,279,389,277 bytes. Comparator matched the separate Mathlib-only statement and rejected both negative controls. [Receipt](../../verification/isolated-square-sine/evidence/receipt.json) · [Scope and reproduction](../../verification/isolated-square-sine/VERIFY.md) |

## Native proof on Lean 4.33.1

Run these commands from `formalizations/SquareSine` in a checkout of this repository with Python 3, Git, Elan and Lake available. The preparation step verifies the source hashes of the 829 imported OAI modules, applies the older-pin changes, and checks the generated files. The cache download supplies Mathlib build artifacts. See the [native sources and revisions](SOURCES.md).

```sh
python3 -I scripts/prepare_oai.py
lake exe cache get
lake build SquareSine
lake env lean -DautoImplicit=false NativeAudit.lean
lake env leanchecker --verbose SquareSine PinnedH1
lake env lean ReusableExamples.lean
```

The expected endpoint is `SquareSine.limit`. The literal proposition in the native file quantifies over natural numbers, uses the real sine in radians, takes its absolute value, and uses `Filter.atTop` for both filters. The public catalogue file contains a placeholder proof. The audit uses its *type* and requires the axiom reports for both the endpoint and the geometric input to contain exactly `propext`, `Classical.choice`, and `Quot.sound`. [Native audit](NativeAudit.lean)

## Local site checker

```sh
python3 -I site/check.py
```

The archive contains source-matched positive stock-checker verdicts for all 136 reductions and 221 terminal proofs. The inventory check walks from the exact catalogue proposition and requires every child to close. For checker revisions, source hashes and a fresh Lean replay, see the [site instructions](site/README.md).

## Independent statement and proof-body checking

The [isolated verifier](../../verification/isolated-square-sine/) has its own Mathlib-only statement of the limit, comparator target, stock Lean declaration replay, and Nanoda configuration. The challenge and solution are elaborated separately. The negative controls exercise a changed target, an admitted solution and an invalid proof body. Check execution status and scope against the verification evidence for the specific endpoint. [Verification file map](FILES.md)
