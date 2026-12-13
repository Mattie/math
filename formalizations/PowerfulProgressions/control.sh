#!/usr/bin/env bash
set -euo pipefail
evidence=${1:-evidence}
sha256sum -c "$evidence/inputs.sha256"
sha256sum -c "$evidence/exports.sha256"
sed '/^theorem spacing_of_abc/,$s/1 - 1 \//1 + 1 \//' Challenge.lean > Altered.lean
diff -u Challenge.lean Altered.lean > "$evidence/control.diff" || test $? -eq 1
grep '^+ .*1 + 1 /' "$evidence/control.diff"
lake env lean -o Altered.olean Altered.lean > "$evidence/control-build.log"
source <(sed -n '/^targets=/,/outParam)/p' verify.sh)
export LEAN_PATH=".:$(lake env printenv LEAN_PATH)"
leanexport Altered -- "${targets[@]}" "${roots[@]}" > Altered.ndjson 2>> "$evidence/control-build.log"
status=0
lake comparator --config comparator.json --challenge-from-export Altered.ndjson \
  --solution-from-export Solution.ndjson > "$evidence/control.log" 2>&1 || status=$?
echo "exit=$status" >> "$evidence/control.log"
cat "$evidence/control.log"
test "$status" = 1
grep -F 'spacing_of_abc' "$evidence/control.log"
