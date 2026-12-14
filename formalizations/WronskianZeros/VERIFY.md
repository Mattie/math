# Verification record

[Build the proof](README.md) · [Paper](../../preprints/A-sharp-log-log-m-error-term-for-counting-p-adic-Wronskian-zeros-December-14-2026/paper.pdf) · [Hosted verification design](../../verification/isolated-wronskian/README.md)

## Local build and replay

A clean project build compiled [125 modules](evidence/rebuild.log) with Lean 4.34.1, using cached packages at the [locked revisions](evidence/pins.log). From this directory, run `sha256sum -c SHA256SUMS` to check the proof sources, locks and build guide. [Stock leanchecker](evidence/fresh.log) also replayed TheoremTwo and its imports in a fresh environment.

The [audit](evidence/axioms.log) covers the two analytic theorems, both geometric versions, the geometric bridge, polynomial reduction and the two wrappers. The [axiom check](evidence/axiom-policy.json) permits only propext, Classical.choice and Quot.sound. Its controls included an imported admission and an extra axiom.

The [export inventory](evidence/inventory.json) identifies the eight theorem bodies. The [rebuilt export](evidence/reproduce.log) had identical bytes. [Nanoda](evidence/nano-receipt.json) and [stock Lean](evidence/stock-receipt.json) checked that same export. Nanoda checked [42,442 declarations](evidence/nano-proof.log). The Lean reader accepted [42,439](evidence/stock-proof.log) because adding Quot also creates Quot.mk, Quot.lift and Quot.ind. The reader used [this implementation](../AffineLogarithms/replay-reader/Main.lean) with lean4export at `076e8e57707e813375e8f9da8bf989799ace9680`, compiled under Lean 4.34.1. The local Nanoda executable is identified by hash.

Both readers accepted the valid fixture. Stock Lean [parsed](evidence/stock-negative-parse.log) and then [rejected](evidence/stock-negative.log) the ill-typed fixture. [Nanoda](evidence/nano-negative.log) rejected it at definitional equality. The large proof export and binaries are omitted.

## Statement comparison

The [challenge](../../verification/isolated-wronskian/Challenge.lean) restates the Mathlib-only specification from [Paper.lean](Paper.lean). Its two admitted statements are comparison inputs. The [proofs](Audit.lean) import neither admission. The [local driver](../../verification/isolated-wronskian/CompareLocal.lean) called Lean Comparator's compareAt and checkAxioms on the challenge and the replayed export. Both statements matched with no definition holes. Replacing 2j by 3j in the second specification produced a mismatch at Paper.second. See the [comparison record](evidence/comparison.json).

This comparison checks the formal statements and their dependencies. Their interpretation still requires reading the definitions against the manuscript. Local comparisons shared a machine and exporter. The [hosted run](https://github.com/Mattie/math/actions/runs/49352299847) checked both theorem statements and the same Lean sources on a fresh runner. See the [scope and artifact digest](../../verification/isolated-wronskian/README.md).

## Provenance

OpenAI Astra agents assisted Ryan Matthew Casper with the proofs, implementation and verification. Copyright © 2026 Ryan Matthew Casper. No additional license is granted for original code. Dependencies retain their own licenses.
