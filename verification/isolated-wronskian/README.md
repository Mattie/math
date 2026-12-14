# Isolated Wronskian verification

The [manual workflow](../../.github/workflows/isolated-wronskian.yml) targets `paper_first` and `paper_second`. It has no push trigger.

## Source verification on December 14, 2026

[Run 49352299847, attempt 1](https://github.com/Mattie/math/actions/runs/49352299847) built the [source snapshot](https://github.com/Mattie/math/tree/f40f5ff0484dda0aeecc83bca299d11cbd34336a/verification/isolated-wronskian) with Lean 4.34.1 and pinned dependencies from the official Mathlib cache. Comparator matched both statements. Lean and Nanoda accepted the solution. The controls rejected a changed statement, a forbidden axiom and an imported admission.

The [run manifest](https://github.com/Mattie/math/blob/f40f5ff0484dda0aeecc83bca299d11cbd34336a/verification/isolated-wronskian/source-sha256.json) pins the same Lean files and comparison configuration as this release. The release adds the paper to the inventory, updates the documentation and uses a manual trigger. The run covered the proof sources only. It did not check the paper or produce a standalone proof export.

GitHub lists the [evidence archive](https://github.com/Mattie/math/actions/runs/49352299847/artifacts/16792187158) for retention until March 14, 2027. Its SHA-256 is `a8da29a63dc69561c3cfc23ffc1555068fd31506082fa778f6d800359323216b`.

[Challenge.lean](Challenge.lean) is the statement specification. Its two proof placeholders occur only in the comparison target. [Solution.lean](Solution.lean) supplies the proof terms from the companion audit. Neither solution imports the challenge. There are no definition holes.

Run these local checks from this directory using Python 3.11 or later.

```sh
python3 -I -B verify.py
python3 -B -m unittest test_verify
```

The first command checks the frozen files. The tests check the separation of source trees, changes to the input inventory, both export lists and the two kernel acceptance messages. To inspect an unbuilt candidate, pass `--stage` and a new directory to the first command.

The hosted job prepares the pinned dependencies and challenge before placing candidate sources in a separate directory. It runs acceptance, mismatch, extra-axiom and imported-admission controls, then compares the two targets with Lean Comparator, stock Lean and Nanoda. It rechecks protected inputs and dependency identity. The workflow retains receipts and logs as a run artifact. See [pins](pins.json), [configuration](config.json) and [input hashes](source-sha256.json).
