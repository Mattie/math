# Powerful progressions

Lean companion to the [preprint](../../preprints/Under-abc-the-spacing-exponent-for-k-term-arithmetic-progressions-of-powerful-numbers-is-2k-4-over-2k-3-December-12-2026/README.md) by Ryan Matthew Casper.

[Solution.lean](Solution.lean) proves the least admissible exponent under classical abc over the rationals. The hypothesis is explicit. The unconditional upper construction uses the recurrence for $x^2-8y^2=1$. The only imported library is Mathlib.

[Challenge.lean](Challenge.lean) states the eight targets independently. Its eight proof holes are intentional. [Audit.lean](Audit.lean) checks the solution declarations, reports their axioms and tests the exponents for lengths four and five.

## Build and replay

Use Linux with the [pinned Lean toolchain](lean-toolchain), the [locked dependencies](lake-manifest.json), and the matching Mathlib cache. Run from a fresh copy of this directory.

```sh
lake exe cache get
lake build Solution
lake env lean Audit.lean
```

For the full comparison, use the pinned toolchain’s binaries on PATH, including `leanexport`, `leanchecker` and `nanoda_bin`. Comparator needs a working bubblewrap installation. Set `COMPARATOR_BWRAP` to its executable if necessary.

```sh
sha256sum -c evidence/inputs.sha256
bash verify.sh replay
bash control.sh replay
```

Use a fresh output directory. Calling the scripts without the directory argument would overwrite recorded evidence. The control changes the sign of the exponent in a temporary challenge and requires Comparator to reject it. The two scripts generate large local exports.

See the [declaration map and verification limits](../../preprints/Under-abc-the-spacing-exponent-for-k-term-arithmetic-progressions-of-powerful-numbers-is-2k-4-over-2k-3-December-12-2026/VERIFY.md) and the [credits and rights](../../preprints/Under-abc-the-spacing-exponent-for-k-term-arithmetic-progressions-of-powerful-numbers-is-2k-4-over-2k-3-December-12-2026/README.md#credits-and-rights).
