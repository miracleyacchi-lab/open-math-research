#!/bin/sh
# Optional alternate enumeration and unresolved threshold tests.
set -eu
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
ulimit -c 0
g++ -O3 -std=c++17 -Wall -Wextra cross.cpp -lgmpxx -lgmp -o "$work/cross"
"$work/cross" > "$work/cross.log"
cmp cross.log "$work/cross.log"
echo "finite group sums verified"
g++ -O3 -std=c++17 -Wall -Wextra branch.cpp -lgmpxx -lgmp -o "$work/limits"
"$work/limits" 30 5000 251 22 30 62750000000000 68 66320000000000 112 69314718055990 > "$work/limit.log"
cmp limit.log "$work/limit.log"
echo "non-certifying trials reproduced"
