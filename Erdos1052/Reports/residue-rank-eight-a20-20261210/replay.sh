#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
TMP=$(mktemp -d);trap 'rm -rf "$TMP"' EXIT
g++ -std=c++17 -O3 residue_gap.cpp -o "$TMP/a"
g++ -std=c++17 -O3 optimized.cpp -o "$TMP/b"
for row in '0 3' '1 4' '3 7' '7 11'; do
 read -r k bits <<< "$row"
 "$TMP/a" "$k" "$bits" 14 | tee "$TMP/primary.log"
 grep -Fxq CLOSED "$TMP/primary.log"
 "$TMP/b" "$k" "$bits" 14 | tee "$TMP/alternate.log"
 grep -Fxq CLOSED "$TMP/alternate.log"
done
python3 rank_bounds.py
python3 four_a20.py
