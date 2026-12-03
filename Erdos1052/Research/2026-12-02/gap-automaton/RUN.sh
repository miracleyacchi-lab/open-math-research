#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
"${CXX:-g++}" -O3 -std=c++17 gap.cpp -o "$tmp/gap"
"${CXX:-g++}" -O3 -std=c++17 verify_gap.cpp -o "$tmp/verify_gap"
"$tmp/gap" 2 16 32 > "$tmp/gaps.tsv"
cmp gaps.tsv "$tmp/gaps.tsv"
"$tmp/verify_gap" < gaps.tsv > "$tmp/gaps_verified.tsv"
cmp gaps_verified.tsv "$tmp/gaps_verified.tsv"
python audit.py > "$tmp/result.json"
cmp result.json "$tmp/result.json"
python verify.py > "$tmp/verification.json"
cmp verification.json "$tmp/verification.json"
python language_audit.py > "$tmp/language_verification.json"
cmp language_verification.json "$tmp/language_verification.json"
echo ALL_EVEN_RUN_GAP_CERTIFICATES_REPRODUCED
