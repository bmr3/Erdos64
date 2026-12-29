#!/usr/bin/env bash
# Sourced by Girth31/reproduce.sh from the repository root.
set -euo pipefail
unset LEAN_PATH LEAN_SRC_PATH
export GIT_TERMINAL_PROMPT=0
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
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
        "$ELAN_HOME/bin/elan" toolchain install "$(cat "$root/Girth31/lean-toolchain")"
      )
    fi
  fi
  (
    cd Girth31
    version=$(lean --version)
    echo "$version"
    [[ "$version" == *'version 4.28.0,'* ]] || { echo "Use Lean 4.28.0" >&2; exit 2; }
  )
}

prepare_mathlib() {
  local rev=8f9d9cff6bd728b17a24e163c9402775d9e6a365
  local -a modules
  mapfile -t modules < <(awk '/^import Mathlib[.]/ {print $2}' Girth31/*.lean | LC_ALL=C sort -u)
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

ensure_lean
prepare_mathlib
echo "Mathlib $(git -C "$MATHLIB_DIR" rev-parse HEAD)"
mlpath=$(cd "$MATHLIB_DIR" && lake env printenv LEAN_PATH)
