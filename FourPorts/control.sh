#!/usr/bin/env bash
# Negative control. The audit must reject a theorem using an extra axiom.
set -euo pipefail
cd "$(dirname "$0")"
checker="$PWD/KernelAudit.lean"
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out"
printf 'axiom madeUp : False\ntheorem fake : False := madeUp\n' > "$out/Bad.lean"
lean --root="$out" -o "$out/Bad.olean" "$out/Bad.lean"
if lean --run "$checker" Bad fake > "$out/test.log" 2>&1; then
  echo "ERROR" >&2
  exit 1
fi
cat "$out/test.log"
grep -q 'unapproved axiom madeUp' "$out/test.log"
echo "PASS rejected an additional axiom"
