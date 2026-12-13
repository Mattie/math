#!/usr/bin/env bash
set -euo pipefail
here=$PWD
src=$here/source
cd "$src"
test "$(git rev-parse HEAD)" = 0d14ff604e1160156f5b9996e9fe5337e3e4d6d7
sha256sum --quiet -c "$here/inputs.sha256"
test "$(git ls-files | wc -l)" = 89
test -z "$(git status --porcelain)"
if [[ $1 == --check ]]; then exit 0; fi
test "$RUNNER_ENVIRONMENT" = github-hosted
cd "$RUNNER_TEMP"
mkdir evidence bootstrap candidate judge
ev=$PWD/evidence
exec > >(tee "$ev/run.log") 2>&1
echo "$GITHUB_SHA $GITHUB_RUN_ID $GITHUB_RUN_ATTEMPT"
git -C "$src" rev-parse HEAD
cp "$here/inputs.sha256" "$ev/"
curl --retry 3 -fLsS https://github.com/leanprover/lean4/releases/download/v4.35.0-rc4/lean-4.35.0-rc4-linux.tar.zst -o lean.tar.zst
echo 'e78e14c54c39a145945833cfcdb219458d650c210847a90dcef8fa8ff05ab51a  lean.tar.zst' | sha256sum -c
tar -xf lean.tar.zst
tool=$PWD/lean-4.35.0-rc4-linux
export PATH="$tool/bin:$PATH"
lean --version | grep c29b6dda4f7c20e3eeaa717c4e565663c5cfa364
git clone https://github.com/ammkrn/nanoda_lib nano
git -C nano checkout --detach 0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929
git -C nano merge-base --is-ancestor 8199c74c8166dc1fff1be3b4bd144cb725268628 HEAD
rustup toolchain install 1.99.0 --profile minimal
(cd nano && cargo +1.99.0 build --release --locked)
nano=$PWD/nano/target/release/nanoda_bin
sha256sum "$tool"/bin/{lake,lean,leanexport} "$nano" | tee "$ev/checkers.sha256"
cp "$src"/{lean-toolchain,lake-manifest.json,Challenge.lean} bootstrap/
cp "$here/lakefile.toml" bootstrap/
(cd bootstrap && lake exe cache get && lake build Challenge)
cmp bootstrap/lake-manifest.json "$src/lake-manifest.json"
deps=$PWD/bootstrap/.lake/packages
while read -r name rev; do
  test "$(git -C "$deps/$name" rev-parse HEAD)" = "$rev"
  git -C "$deps/$name" diff --exit-code HEAD
  echo "$name $rev"
done < <(jq -r '.packages[] | [.name,.rev] | @tsv' bootstrap/lake-manifest.json)
inventory() { find "$deps" -type f ! -path '*/.git/*' -print0 | sort -z | xargs -0 sha256sum | sha256sum; }
inventory > "$ev/deps.sha256"
cp -r "$src"/{LambertGap,LambertGap.lean,Challenge.lean,Solution.lean,Audit.lean,lean-toolchain,lake-manifest.json} candidate/
cp "$here/lakefile.toml" candidate/
mkdir -p candidate/.lake/packages candidate/.lake/build
cp "$src/lambert-comparator.json" judge/comparator.json
docker pull ubuntu:24.04
image=$(docker image inspect ubuntu:24.04 --format '{{.Id}}')
echo "$image"
test "$(df -PB1 . | awk 'NR==2{print $4}')" -gt 10737418240
box=(docker run --rm --network none --cap-drop ALL --security-opt no-new-privileges --read-only
  --user "$(id -u):$(id -g)" --memory=12g --cpus=4 --pids-limit 2048 --tmpfs /tmp:exec
  -v /usr:/usr:ro -v "$tool:/lean:ro" -e PATH=/lean/bin:/usr/bin:/bin -e HOME=/tmp -e LEAN_NUM_THREADS=3)
build=("${box[@]}" -v "$PWD/candidate:/project:ro" -v "$PWD/candidate/.lake:/project/.lake:rw"
  -v "$deps:/project/.lake/packages:ro" -w /project "$image")
"${build[@]}" bash -ec 'test ! -w Challenge.lean && test ! -w .lake/packages/mathlib && test -w .lake/build && test ! -e /var/run/docker.sock'
"${build[@]}" lake build LambertGap Challenge Solution
"${build[@]}" lake env lean -DwarningAsError=true Audit.lean > "$ev/audit.log"
test "$(grep -c 'depends on axioms\|does not depend on any axioms' "$ev/audit.log")" -eq 111
roots=(propext Quot.sound Classical.choice Quot Quot.mk Quot.lift Quot.ind
 Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
 Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat
 List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam)
# Run the trusted kernel on exported data only. The outer read-only Docker
# namespace provides isolation for both controls and the real comparison.
compare() {
  "${box[@]}" -v "$PWD:/judge:ro" -w /judge "$image" lake comparator --inadvisably-no-sandbox "$@"
}
mkdir controls
(
 cd controls
 export LEAN_PATH=.
 jq '.theorem_names=["testClaim"]' ../judge/comparator.json > comparator.json
 for kind in valid mismatch axiom; do
   case "$kind" in
     valid) echo 'theorem testClaim : True := True.intro' ;;
     mismatch) echo 'theorem testClaim : 0 = 0 := rfl' ;;
     axiom) printf 'axiom extra : True\ntheorem testClaim : True := extra\n' ;;
   esac > Fixture.lean
   lean -o Fixture.olean Fixture.lean
   leanexport Fixture -- testClaim "${roots[@]}" > "$kind.ndjson"
 done
 for kind in valid mismatch axiom; do
   if compare --config comparator.json --challenge-from-export valid.ndjson --solution-from-export "$kind.ndjson" > "$ev/$kind.log" 2>&1; then
     test "$kind" = valid
     grep -F 'Your solution is okay!' "$ev/$kind.log"
   else
     cat "$ev/$kind.log"
     test "$kind" != valid
     if [[ $kind == mismatch ]]; then grep -F 'theorem statement do not match' "$ev/$kind.log"; else grep -F 'Illegal axiom detected' "$ev/$kind.log"; fi
   fi
 done
)
targets=(LambertGap.irrationalityInWiderRange LambertGap.irrational_fortySixOverNine LambertGap.irrational_threeThirtyThreeOverTwentyEight)
for module in Challenge Solution; do
  "${build[@]}" lake env leanexport "$module" -- "${targets[@]}" "${roots[@]}" > "judge/$module.ndjson"
done
sha256sum judge/*.ndjson | tee "$ev/exports.sha256"
judge=("${box[@]}" -v "$PWD/judge:/judge:ro" -v "$nano:/nano:ro" -w /judge "$image")
(cd judge && compare --config comparator.json --challenge-from-export Challenge.ndjson --solution-from-export Solution.ndjson) 2>&1 | tee "$ev/lean.log"
grep -F 'Lean default kernel accepts the solution' "$ev/lean.log"
grep -F 'Your solution is okay!' "$ev/lean.log"
cp "$here/nanoda.json" judge/
"${judge[@]}" /nano nanoda.json 2>&1 | tee "$ev/nanoda.log"
grep -E 'Checked [1-9][0-9]+ declarations with no errors' "$ev/nanoda.log"
sha256sum -c "$ev/exports.sha256"
inventory | cmp - "$ev/deps.sha256"
(cd "$src" && sha256sum --quiet -c "$here/inputs.sha256")
printf '%s\n' "${targets[@]}" > "$ev/targets.txt"
(cd "$ev" && sha256sum *.sha256 *.txt audit.log lean.log nanoda.log valid.log mismatch.log axiom.log > receipt)
echo 'PASS: all three declarations'
