#!/usr/bin/env bash
# Numerical replay only. Does not assert or write any Lean acceptance stamp.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
quick=$(realpath "${1:?Pass the pinned archived quick.cpp}")
out=$(realpath -m "${2:?Pass an output directory}")
printf '%s  %s\n' 8788bc98dc930fd9202f46af29414e0591870f8d8adc7d2a7b90cc3aecadc826 "$quick" | sha256sum -c -
mkdir -p "$out"
python3 "$here/instrument_quick.py" "$quick" "$out/quick-traced.cpp"
g++ -O2 "$out/quick-traced.cpp" -o "$out/quick-traced"
"$out/quick-traced" --archived <"$here/input.txt" >"$out/receipt.txt" 2>"$out/trace.txt"
cmp "$here/receipt.txt" "$out/receipt.txt"
python3 "$here/check_d8.py" "$out/trace.txt" "$out/d8-structure-and-pivots.json"
printf '%s  %s\n' 7c7e49e9bae44c2d81b0d474b07b0f09d2a014313d0ecab679cfb3ab755f0e85 "$out/d8-structure-and-pivots.json" | sha256sum -c -
