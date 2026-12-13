# Checking the corollaries

The proof uses Lean 4.34.1. [OpenAI's source tree](https://github.com/openai/math/tree/2c4c41bc28c6b9ea621a8ca587988cfff55c269c/lean) pins Mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612`. The only imports outside the OpenAI repository needed by these targets come from Lean and Mathlib.

## Compile the proof

Run the following in Bash on Linux with Git and Elan, starting in this directory. The commands prepare a fresh Lake project containing just the required libraries. The first build compiles 952 OpenAI modules.

```bash
set -euo pipefail
work=$(mktemp -d)
cp Specialization*.lean ElementaryPeriods*.lean comparator.json ElementaryPeriods.json "$work/"
cd "$work"
git init -q upstream
git -C upstream fetch --depth=1 https://github.com/openai/math.git \
  2c4c41bc28c6b9ea621a8ca587988cfff55c269c
git -C upstream checkout FETCH_HEAD -- lean/OAI lean/lean-toolchain \
  lean/ComparatorChallenges/CurvePeriodApproximation.lean
cp upstream/lean/lean-toolchain .
cat > lakefile.lean <<'EOF'
import Lake
open Lake DSL

package PiPowers where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git "https://github.com/leanprover-community/mathlib4.git" @
  "d13f23b723b8a846827a245b89c10fc7d3f11612"

lean_lib OAI where
  srcDir := "upstream/lean"
lean_lib ComparatorChallenges where
  srcDir := "upstream/lean"
lean_lib Specialization
lean_lib SpecializationChallenge
lean_lib ElementaryPeriods
lean_lib ElementaryPeriodsChallenge
EOF
lake update
lake exe cache get
lake build Specialization ElementaryPeriods
```

The proof prints the axioms of OpenAI’s exponent theorem and the seven corollaries. The listed axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Compare the statements and replay the proofs

[SpecializationChallenge.lean](SpecializationChallenge.lean) imports OpenAI’s [original challenge](https://github.com/openai/math/blob/2c4c41bc28c6b9ea621a8ca587988cfff55c269c/lean/ComparatorChallenges/CurvePeriodApproximation.lean) and states the three corollaries separately. The placeholders belong to the challenge. The solution imports the proof modules. [comparator.json](comparator.json) lists all four declarations and the permitted axioms.

[ElementaryPeriodsChallenge.lean](ElementaryPeriodsChallenge.lean) states four further claims with only Mathlib imported. [ElementaryPeriods.json](ElementaryPeriods.json) lists these targets.

Continue in the same shell. Export both modules using Lean 4.34.1, then use Lean 4.36.0’s Comparator on the exports. The extra names supply built-in declarations used by the checker.

```bash
lake build SpecializationChallenge ElementaryPeriodsChallenge
git init -q exporter
git -C exporter fetch --depth=1 https://github.com/leanprover/lean4export.git \
  05d43a2bc773b40ecfdebb32294192a5ef756951
git -C exporter checkout --detach FETCH_HEAD
(cd exporter && lake +leanprover/lean4:v4.34.1 --keep-toolchain build lean4export)
builtins=(
  Quot Quot.mk Quot.lift Quot.ind propext Quot.sound Classical.choice
  Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
  Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight
  String.ofList Char.ofNat List eagerReduce Nat String String.mk Char
  optParam autoParam semiOutParam outParam
)
ulimit -s unlimited
compare() {
  local solution=$1 config=$2 module
  shift 2
  for module in "${solution}Challenge" "$solution"; do
    lake env "$work/exporter/.lake/build/bin/lean4export" "$module" -- "$@" "${builtins[@]}" \
      > "$module.ndjson"
  done
  lake +leanprover/lean4:v4.36.0 comparator --config "$config" \
    --challenge-from-export "${solution}Challenge.ndjson" --solution-from-export "$solution.ndjson"
}
compare Specialization comparator.json \
  OAI.NumberTheory.Transcendence.CurvePeriods.irrationality_exponent \
  CurvePeriodReplay.pi_pow_exponent CurvePeriodReplay.pi_squared_exponent \
  CurvePeriodReplay.zeta_two_exponent
compare ElementaryPeriods ElementaryPeriods.json \
  CurvePeriodReplay.pi_zpow_exponent CurvePeriodReplay.log_exponent \
  CurvePeriodReplay.affine_log_exponent CurvePeriodReplay.zeta_even_exponent
```

Comparator checks each declaration against its challenge, enforces the axiom list and replays the proof with the Lean kernel.
