#!/bin/sh
# Repeat finite checks in a clean temporary directory. This script does not run historical files.
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
python3 check.py > "$work/check.log"
diff -u check.log "$work/check.log"
python3 paths_check.py > "$work/paths_check.log"
diff -u paths_check.log "$work/paths_check.log"
g++ -std=c++17 -O3 -Wall paths_check.cpp -lgmpxx -lgmp -o "$work/paths_check"
for d in 1 2 3 4 5; do
    "$work/paths_check" "$d"
done > "$work/cpp.log"
diff -u paths_cpp.log "$work/cpp.log"
echo 'Finite checks for D <= 5 passed.'
