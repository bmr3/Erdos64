#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mode="${1:-full}"
if [[ $# -gt 1 || ("$mode" != --core && "$mode" != full) ]]; then
  echo "Usage: ./verify.sh [--core]" >&2
  exit 2
fi
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
version=$(lean --version)
echo "$version"
[[ "$version" == *'version 4.28.0,'* ]] || { echo "Requires Lean 4.28.0" >&2; exit 2; }
if [[ "$mode" == full ]]; then
  rev=8f9d9cff6bd728b17a24e163c9402775d9e6a365
  ml="${MATHLIB_DIR:-$PWD/../.lake/packages/mathlib}"
  [[ -d "$ml/.lake/build/lib/lean" ]] || { echo "Missing compiled Mathlib. See README.md" >&2; exit 2; }
  actual=$(git -C "$ml" rev-parse HEAD)
  echo "Mathlib $actual"
  [[ "$actual" == "$rev" ]] || { echo "Requires Mathlib $rev" >&2; exit 2; }
  for dir in "$ml" "$ml"/.lake/packages/*; do
    if [[ -d "$dir/.lake/build/lib/lean" ]]; then
      LEAN_PATH="$LEAN_PATH:$dir/.lake/build/lib/lean"
    fi
  done
fi
compile() {
  for file in "$@"; do
    echo "Compiling $file.lean"
    lean -DwarningAsError=true -o "$out/$file.olean" "$file.lean"
  done
}
compile Defs PentArith Lift Small Matching Third Net Schedule Ports Line Closing Prefix Overlap Triangles Returns Probe Bypass FourSites
lean --run KernelAudit.lean FourSites EG.Q.Net.extend EG.Q.four_sites
if [[ "$mode" == full ]]; then
  compile Bridge PackingBridge ExactGraph LocalChart FourMathlib Degenerate Main
  lean --run KernelAudit.lean Main EG.four_ports_exact EG.four_connections EG.four_port_subgraph EG.quotient_degenerate EG.four_core
fi
echo "PASS ($mode)"
