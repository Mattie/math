#!/usr/bin/env bash
# Run at project root on Lean 4.35.0-rc4 with the locked dependencies available.
set -euo pipefail
evidence=${1:-evidence}
mkdir -p "$evidence"
lean --version > "$evidence/toolchain.log"
sha256sum Challenge.lean Solution.lean Audit.lean lakefile.toml lean-toolchain lake-manifest.json comparator.json verify.sh > "$evidence/inputs.sha256"
sha256sum "$(which lean)" "$(which lake)" "$(which leanexport)" "$(which leanchecker)" "$(which nanoda_bin)" > "$evidence/checkers.sha256"
lake build Challenge Solution 2>&1 | tee "$evidence/lake.log"
lake env lean Audit.lean 2>&1 | tee "$evidence/axioms.log"
targets=(PowerfulProgressions.{radical_block,weighted_spacing,spacing_lower,spacing_upper,spacing_exact,marked_of_abc,lower_of_abc,spacing_of_abc})
roots=(propext Quot.sound Classical.choice Quot Quot.mk Quot.lift Quot.ind
  Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
  Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat
  List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam)
for mod in Challenge Solution; do
  lake env leanexport "$mod" -- "${targets[@]}" "${roots[@]}" > "$mod.ndjson" 2> "$evidence/$mod.log"
done
sha256sum Challenge.ndjson Solution.ndjson > "$evidence/exports.sha256"
sed '1s/^{/{"external_kernels":{"nanoda":["nanoda_bin"]},/' comparator.json > "$evidence/local.json"
lake comparator --config "$evidence/local.json" --challenge-from-export Challenge.ndjson \
  --solution-from-export Solution.ndjson 2>&1 | tee "$evidence/comparator.log"
grep -Fi 'Lean default kernel accepts the solution' "$evidence/comparator.log"
grep -Fi 'nanoda kernel accepts the solution' "$evidence/comparator.log"
sha256sum -c "$evidence/inputs.sha256"
