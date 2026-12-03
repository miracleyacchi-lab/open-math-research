#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
sha256sum -c SHA256SUMS
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
c++ -O3 -std=c++17 -Wall -Wextra periods.cpp -o "$work/periods"
"$work/periods" 12 > "$work/forward.tsv"
"$work/periods" 12 reverse > "$work/reverse.tsv"
cmp periods.tsv "$work/forward.tsv"
cmp periods_reverse.tsv "$work/reverse.tsv"
python audit.py > "$work/result.json"
cmp result.json "$work/result.json"
python verify.py > "$work/verification.json"
cmp verification.json "$work/verification.json"
cat "$work/verification.json"
echo ALL_CHARGED_HALF_CERTIFICATES_REPRODUCED
