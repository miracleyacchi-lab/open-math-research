#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp controls.json verification.json gaps.json independent.json "$tmp/"
python audit.py > verification.json
python gap_search.py > gaps.json
python verify.py > independent.json
for f in controls.json verification.json gaps.json independent.json; do cmp "$tmp/$f" "$f"; done
sha256sum -c SHA256SUMS
printf '%s\n' ALL_DOMINANT_FRONTIER_CERTIFICATES_REPRODUCED
