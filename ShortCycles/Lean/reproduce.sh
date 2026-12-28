#!/usr/bin/env bash
set -euo pipefail
src=""
if [ "$#" -gt 0 ]; then src=$(realpath "$1"); fi
cd "$(dirname "$0")"
unset LEAN_SRC_PATH LEAN_PATH
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
lean --version
[[ "$(lean --version)" == *'version 4.28.0,'* ]] || { echo 'Use Lean 4.28.0'; exit 2; }
sha256sum -c PROOF.sha256
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
cp *.lean lean-toolchain "$out/"
cd "$out"
if [ -z "$src" ]; then
  curl -fsSL https://raw.githubusercontent.com/Neverbornex/erdos64-cycle-lengths/ac503569af883b49de8f28cb9f7a6839b3316286/high-girth/GirthExistence.lean -o GirthExistence.lean
else
  cp "$src" GirthExistence.lean
fi
echo '19c0bcd4fab95bacb90e3760baaee66e17b7971f9feec0700361f4c5cc85dc23  GirthExistence.lean' | sha256sum -c -
sed 's/Int.ofNat_mul/Int.natCast_mul/g;s/Int.ofNat_add/Int.natCast_add/g' GirthExistence.lean > Base.lean
echo 'cd5c5e29f8c8ccb897af38358a4f68796f7189d8a832108fb6de0efb5111c51e  Base.lean' | sha256sum -c -
export LEAN_PATH="$out"
printf "axiom artificial : False\ntheorem test : False := artificial\n" > Bad.lean
lean -o Bad.olean Bad.lean
if lean --run KernelAudit.lean Bad test >neg.log 2>&1; then exit 4; fi
grep -q "unapproved axiom artificial" neg.log
echo "Negative control passed"
echo "Compiling Base"
lean -o Base.olean Base.lean >dep.log 2>&1 || { tail -60 dep.log; exit 1; }
for name in Checks Data WindowData CrowdChecks CrowdData Shift Targets; do
  echo "Compiling $name"
  lean -DwarningAsError=true -o "$name.olean" "$name.lean"
done
lean --run KernelAudit.lean Targets Shift64.localStep Shift64.telescope Shift64.moments Walk64.jump Walk64.firstJump Walk64.terminalColumns Check64.opening Check64.validated Crowd64.validated StageZero.Survival.no_small_cycles
echo 'PASS kernel checks of lemmas and numerical certificate only'
