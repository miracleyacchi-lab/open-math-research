#!/bin/sh
# Run from this directory of the repository. The full run uses about 1.4 GiB.
set -eu
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
ulimit -c 0
if [ "$#" = 0 ]; then
    g++ -O3 -std=c++17 -Wall -Wextra branch.cpp -lgmpxx -lgmp -o "$work/check"
    "$work/check" 30 5000 251 22 \
      111 69314000000000 110 69260000000000 105 69000000000000 100 68650000000000 \
      90 68000000000000 80 67240000000000 50 64900000000000 25 62340000000000 \
      28 62750000000000 66 66320000000000 92 68140000000000 101 68730000000000 \
      106 69028000000000 108 69174000000000 > "$work/cover.log"
    cmp cover.log "$work/cover.log"
    echo "cover verified"
    "$work/check" 27 100 151 14 growth 1 70000000000000 5 47010000000000 > "$work/growth.log"
    "$work/check" 27 1000 151 14 growth 10 37160000000000 20 27800000000000 \
      25 24000000000000 30 21500000000000 40 15500000000000 50 10000000000000 >> "$work/growth.log"
    cmp growth.log "$work/growth.log"
    echo "growth verified"
    g++ -O2 -std=c++17 -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=undefined branch.cpp -lgmpxx -lgmp -o "$work/sanitized"
    "$work/sanitized" 27 40000 151 14 \
      1 64950000000000 5 65200000000000 10 65530000000000 20 66300000000000 \
      25 66800000000000 40 68000000000000 > "$work/small.log"
    cmp small.log "$work/small.log"
    echo "small verified (UBSan)"
else
    [ "$#" = 1 ] && [ "$1" = --logs ] || exit 2
    echo "Using saved C++ results."
fi
for f in counts parents residues; do
    python3 -B "$f.py" > "$work/$f.log"
    cmp "$f.log" "$work/$f.log"
    echo "$f verified"
done
python3 -B growth.py > "$work/growth-check.log"
cmp growth-check.log "$work/growth-check.log"
echo "growth inequalities verified"
