#!/usr/bin/env bash
set -euo pipefail
if (( $# > 1 )); then echo "Usage: bash ShortCycles/reproduce.sh [path/to/GirthExistence.lean]" >&2; exit 2; fi
args=()
if (( $# )); then args=("$(realpath "$1")"); fi
cd "$(dirname "$0")"
sha256sum --quiet -c SHA256SUMS
python3 -B Window/check.py
python3 -B Deficit/check.py
bash compare.sh
bash Lean/reproduce.sh "${args[@]}"
echo 'PASS ShortCycles arithmetic, table regeneration and named kernel targets'
