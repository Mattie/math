# Isolated Wronskian verification

The [workflow](../../.github/workflows/isolated-wronskian.yml) targets `paper_first` and `paper_second`. The push trigger is limited to verification and proof changes on `test/wronskian-hosted`. This run covers the Lean companion and verifier only. This package records preparation for a hosted run. No hosted result is claimed.

[Challenge.lean](Challenge.lean) is the statement specification. Its two proof placeholders occur only in the comparison target. [Solution.lean](Solution.lean) supplies the proof terms from the companion audit. Neither solution imports the challenge. There are no definition holes.

Run these local checks from this directory using Python 3.11 or later.

```sh
python3 -I -B verify.py
python3 -B -m unittest test_verify
```

The first command checks the frozen files. The tests check the separation of source trees, changes to the input inventory, both export lists and the two kernel acceptance messages. To inspect an unbuilt candidate, pass `--stage` and a new directory to the first command.

The hosted job prepares the pinned dependencies and challenge before placing candidate sources in a separate directory. It runs acceptance, mismatch, extra-axiom and imported-admission controls, then compares the two targets with Lean Comparator, stock Lean and Nanoda. It rechecks protected inputs and dependency identity. The workflow retains receipts and logs as a run artifact. See [pins](pins.json), [configuration](config.json) and [input hashes](source-sha256.json).
