#!/usr/bin/env bash
# Rebuild the FourPorts package from the tracked files.
set -euo pipefail
cd "$(dirname "$0")"
root="$PWD"
mode="${1:---all}"
case "$mode" in
  --all|--lean|--core|--python|--paper) ;;
  *) echo "Usage: bash reproduce.sh [--all|--lean|--core|--python|--paper]" >&2; exit 2 ;;
esac
[[ $# -le 1 ]] || exit 2
mkdir -p "$root/build"
unset LEAN_PATH LEAN_SRC_PATH
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
export GIT_TERMINAL_PROMPT=0

check_inputs() {
  (cd FourPorts && sha256sum --quiet -c SHA256SUMS && sha256sum --quiet -c PROOF.sha256)
  echo 'PASS tracked FourPorts checksums'
}

ensure_lean() {
  # Prefer the selected toolchain. On a clean Linux x86-64 machine use
  # a project-local installation without touching the user's shell profile.
  if [[ -x "$root/.lake/elan/bin/elan" ]] || ! command -v lean >/dev/null; then
    export ELAN_HOME="$root/.lake/elan"
    export PATH="$ELAN_HOME/bin:$PATH"
    if [[ ! -x "$ELAN_HOME/bin/elan" ]]; then
      if [[ "$(uname -s)-$(uname -m)" != Linux-x86_64 ]]; then
        echo "Install Lean 4.28.0 with elan or put lean and lake on PATH." >&2
        exit 2
      fi
      mkdir -p "$root/.lake/bootstrap"
      (
        cd "$root/.lake/bootstrap"
        curl -fLsS --retry 3 -o elan.tar.gz \
          https://github.com/leanprover/elan/releases/download/v4.5.0/elan-x86_64-unknown-linux-gnu.tar.gz
        echo "797beeb1244d07a6887942f85b32b5c03339c5a69adbb24ffa6ca747eb6bd5e4  elan.tar.gz" | sha256sum -c -
        tar xzf elan.tar.gz elan-init
        ./elan-init --no-modify-path -y --default-toolchain none
        "$ELAN_HOME/bin/elan" toolchain install "$(cat "$root/FourPorts/lean-toolchain")"
      )
    fi
  fi
  (
    cd FourPorts
    version=$(lean --version)
    echo "$version"
    [[ "$version" == *'version 4.28.0,'* ]] || { echo "Use Lean 4.28.0" >&2; exit 2; }
  )
}

prepare_mathlib() {
  local rev=8f9d9cff6bd728b17a24e163c9402775d9e6a365
  local -a modules=(Mathlib.Combinatorics.SimpleGraph.Paths Mathlib.Data.Set.Card)
  local ml="${MATHLIB_DIR:-$root/.lake/packages/mathlib}"
  if [[ -z "${MATHLIB_DIR:-}" && ! -e "$ml" ]]; then
    mkdir -p "$root/.lake/packages"
    git clone --depth 1 --branch v4.28.0 https://github.com/leanprover-community/mathlib4.git "$ml"
  fi
  ml=$(cd "$ml" && pwd)
  [[ "$(git -C "$ml" rev-parse HEAD)" == "$rev" ]] || { echo "Requires Mathlib $rev" >&2; exit 2; }
  git -C "$ml" diff --quiet HEAD -- || { echo "Tracked Mathlib files differ from $rev" >&2; exit 2; }
  if [[ -z "${MATHLIB_DIR:-}" ]]; then
    (
      cd "$ml"
      if ! lake exe cache get "${modules[@]}"; then
        echo "Cache unavailable, building the required dependencies from source."
        lake build "${modules[@]}"
      fi
      for module in "${modules[@]}"; do
        if [[ ! -f ".lake/build/lib/lean/${module//./\/}.olean" ]]; then
          lake build "$module"
        fi
      done
    )
  fi
  export MATHLIB_DIR="$ml"
}

check_inputs
if [[ "$mode" == --core || "$mode" == --lean || "$mode" == --all ]]; then
  ensure_lean
  verify_mode=full
  if [[ "$mode" == --core ]]; then verify_mode=--core; else prepare_mathlib; fi
  (
    cd FourPorts
    sha256sum -c PROOF.sha256
    bash control.sh
    bash verify.sh "$verify_mode"
  ) 2>&1 | tee "$root/build/lean.log"
fi
if [[ "$mode" == --python || "$mode" == --all ]]; then
  (
    cd FourPorts
    python3 -B four_ports.py < delay5.json
    python3 -B four_ports.py < local.json
    python3 -B -u test_ports.py
  ) 2>&1 | tee "$root/build/python.log"
fi
if [[ "$mode" == --paper || "$mode" == --all ]]; then
  bash build_paper.sh
fi
check_inputs
echo "PASS FourPorts $mode"
