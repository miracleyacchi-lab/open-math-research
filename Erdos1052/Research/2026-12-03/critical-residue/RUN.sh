#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for f in controls.json verification.json independent.json gaps.json independent_gaps.json; do cp "$f" "$tmp/$f"; done
python audit.py > verification.json
python verify.py > independent.json
python gap_search.py > gaps.json
python verify_gaps.py > independent_gaps.json
for f in controls.json verification.json independent.json gaps.json independent_gaps.json; do cmp "$tmp/$f" "$f"; done
sha256sum -c SHA256SUMS
printf '%s\n' ALL_CRITICAL_RESIDUE_CERTIFICATES_REPRODUCED
