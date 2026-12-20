# Verifying the interior-array theorems

The proof project uses Lean 4.37.0 with [Mathlib at b19a33db](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a). The [manifest](lean/lake-manifest.json) pins the full dependency graph. The project has one proof entry point, [Solution](lean/Solution.lean), and an independent [Challenge](lean/Challenge.lean) importing only Mathlib. The latter contains one intentional placeholder per comparison target. It never enters the proof import graph.

## Build from source

With Elan, Git and Python 3.10 or later available, run the following from the paper directory.

~~~sh
cd lean
lake exe cache get
lake build Challenge Solution
cd ..
~~~

The challenge build reports eight intentional admission warnings. The proof is built separately. For an additional source audit on a clean checkout, use the pinned built dependency objects and point the checker at the actual toolchain binary. The following shell commands use Elan to locate it.

~~~sh
LEAN=$(cd lean && elan which lean)
python3 scripts/verify.py --lean "$LEAN" \
  --mathlib lean/.lake/packages/mathlib --packages lean/.lake/packages \
  --receipt source-run.json
~~~

Use an unused filename for the receipt. Keep Python assertions enabled. The script checks the [source inventory](lean/spec.json) and dependency revisions, requires tracked dependency files to be clean, and rebuilds the 39 proof modules in a temporary empty object directory. It rejects warnings in the proof and checks the transitive axioms of all eight targets. It accepts a proved test statement, rejects an imported admission and an imported foreign axiom, and clears these fixtures before the source build.

The [source receipt](evidence/source-check.json) and [printed definitions and statements](evidence/statements.txt) record the checked candidate. The axiom policy permits only `propext`, `Classical.choice` and `Quot.sound`. The audit uses existing dependency objects. Its source scan is a preliminary check. These records do not certify a fresh build of Mathlib or an independent kernel replay.

## What the statements mean

All eight [Comparator targets](lean/comparator.json) are in `Erdos406Runs.Intervals`.

| Paper | Lean declaration | Meaning |
|---|---|---|
| Theorem 1 | [rectangles](lean/Rectangles.lean) | Existence of a visible array is equivalent to the adjacent-pair rule for at least three cubings and any positive width. |
| Theorem 1 | [allArrays](lean/Rectangles.lean) | A single bounded valuation and cut work for every coefficient. The first residue is chosen before the array and after the coefficient. Exponents exceed any specified threshold. |
| Theorem 1 | [readThree](lean/Rectangles.lean) | Equality modulo the word modulus in the first three rows recovers the coefficient to one digit less. Only two transitions are needed once the rule is assumed. |
| Theorem 1 | [distinguish](lean/Rectangles.lean) | For any occurring array, the other coefficients giving it are exactly those congruent modulo the reduced modulus. |
| Theorem 1 | [fixedCount](lean/RectangleCount.lean) | Count at one coefficient, including width one. |
| Theorem 1 | [allCount](lean/RectangleCount.lean) | Count the union over all coefficients without multiplicity. |
| Theorem 2 | [criterion](lean/Universal.lean) | A clean array exists exactly when the two free inputs can make all pattern words clean, for $n\ge J\ge3$. |
| Lemma 4 | [construct](lean/Universal.lean) | Common parameters and arbitrary extra low digits in the interval width, with coefficient shifted by that many places. This includes the optional clean depth of row zero. |

[Digits](lean/Digits.lean) defines the normalized powers and the exact valuation condition. [IntervalData](lean/IntervalData.lean) distinguishes an actual occurrence from a word test. [RestartPowers](lean/RestartPowers.lean) states the signed cut bound with the parameter instantiated at twice the number of cubings. [NoWrap](lean/NoWrap.lean) and [VisibleRule](lean/VisibleRule.lean) give the necessity of the recurrence. [MarkPlan](lean/MarkPlan.lean) and [MarkCluster](lean/MarkCluster.lean) use three times the basic separation length. [Prescribe](lean/Prescribe.lean) builds the input and [Guard](lean/Guard.lean) recovers the incoming bits. [RectangleCode](lean/RectangleCode.lean) and [RectangleBijection](lean/RectangleBijection.lean) code finite arrays using a bit string that excludes the all-ones choice to remove duplicate constant strings.

The paper obtains necessity in Theorem 2 by replacing low digits in the visible recurrence. The Lean proof in [IntervalLift](lean/IntervalLift.lean) instead uses [adjacent rows](lean/RestartRows.lean) at successively higher cuts. Both proofs concern existence of a clean array, which may differ from the originally observed one.

The [formalization metadata](lean/formalization.yaml) identifies the comparison targets and mathematical sources. The comparison configuration is provided for a separate check. No registry decision or independent checker acceptance is asserted.

### Scope of the local receipts

The local receipts refer to the [original inventory](https://github.com/Mattie/math/blob/e02ca86c5be9479af686c7e1a5e63ed87d66af2d/preprints/ternary-interior-arrays/lean/spec.json). The proof sources, theorem statements and comparison targets are unchanged. The separate challenge now uses the same power instances and pattern matchers as the solution so that Lean's Comparator can compare the compiled definitions directly. The [current inventory](lean/spec.json) records the revised challenge hash.
