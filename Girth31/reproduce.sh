#!/usr/bin/env bash
# Run from any directory. The optional argument is the pinned upstream file.
set -euo pipefail
[[ $# -le 1 ]] || { echo 'usage: bash Girth31/reproduce.sh [GirthExistence.lean]' >&2; exit 2; }
src=""
if [[ $# -eq 1 ]]; then src=$(realpath "$1"); fi
cd "$(dirname "$0")/.."
root=$PWD
export LC_ALL=C.UTF-8
sha256sum --quiet -c Girth31/SHA256SUMS
echo 'PASS source manifest'
(
  cd ShortCycles
  sha256sum --quiet -c SHA256SUMS
  python3 -B Window/check.py
  bash compare.sh
)
source Girth31/environment.sh
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
cp Girth31/*.lean Girth31/lean-toolchain "$out/"
cp ShortCycles/Lean/{Checks,Data,WindowData,Shift,KernelAudit}.lean "$out/"
cd "$out"
if [[ -z "$src" ]]; then
  curl -fsSL --retry 3 https://raw.githubusercontent.com/Neverbornex/erdos64-cycle-lengths/ac503569af883b49de8f28cb9f7a6839b3316286/high-girth/GirthExistence.lean -o upstream.txt
else
  cp "$src" upstream.txt
fi
echo '19c0bcd4fab95bacb90e3760baaee66e17b7971f9feec0700361f4c5cc85dc23  upstream.txt' | sha256sum -c -
sed 's/Int.ofNat_mul/Int.natCast_mul/g;s/Int.ofNat_add/Int.natCast_add/g' upstream.txt > Base.lean
echo 'cd5c5e29f8c8ccb897af38358a4f68796f7189d8a832108fb6de0efb5111c51e  Base.lean' | sha256sum -c -
export LEAN_PATH="$out:$mlpath"
python3 -B "$root/Girth31/build.py"
# A bogus theorem relying on a new axiom must fail inspection.
printf 'axiom artificial : False\ntheorem test : False := artificial\n' > Bad.lean
lean -o Bad.olean Bad.lean
if lean --run KernelAudit.lean Bad test >neg.log 2>&1; then exit 4; fi
grep -q 'unapproved axiom artificial' neg.log
echo 'PASS rejected planted axiom'
lean --run KernelAudit.lean Main31 Girth31.main Girth31.theorem1 Girth31.literal \
  Girth31.robust Girth31.commonPower Girth31.commonShort Girth31.commonThirty \
  Girth31.corollary2 Girth31.packingLog Girth31.corollary3 Girth31.forced30 \
  Girth31.Packing.vertexDisjoint Girth31.cap_least Girth31.cap_ge Girth31.cap_lt
echo 'PASS Girth31 graph theorem and packing corollaries'
