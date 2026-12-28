#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cp make.py search.cpp columns.dat confirm.py "$tmp"
cd "$tmp"
mv columns.dat reference
g++ -std=c++17 -Ofast -march=native search.cpp -o search
./search > candidate
python3 make.py candidate
if cmp columns.dat reference; then
  echo "PASS identical certificate"
else
  echo "Floating point candidate differs. Testing the regenerated certificate."
fi
python3 confirm.py
