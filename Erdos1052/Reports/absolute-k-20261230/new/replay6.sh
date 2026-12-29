#!/bin/sh
# Full D=6 computation. Six disjoint residues, run sequentially to limit memory.
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
g++ -std=c++17 -O3 -Wall paths_range.cpp -lgmpxx -lgmp -o "$work/range"
g++ -std=c++17 -O3 -Wall paths_narrow.cpp -lgmpxx -lgmp -o "$work/narrow"
for i in 0 1 2 3 4 5; do
    exe=range
    if [ "$i" -eq 2 ]; then exe=narrow; fi
    "$work/$exe" 6 "$i" 6 >"$work/$i.log"
done
cat "$work"/[0-5].log >"$work/combined.log"
diff -u paths_range.log "$work/combined.log"
echo 'All six D=6 residues reproduced.'
