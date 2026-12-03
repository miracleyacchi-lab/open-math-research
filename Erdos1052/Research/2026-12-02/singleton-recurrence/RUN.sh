#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp audit.py verify.py gap_search.py gap_cases.py "$tmp/"
cd "$tmp"
python audit.py > verification.json
python gap_cases.py > gap_verification.json
python verify.py > independent.json
for f in controls.json verification.json gap_verification.json independent.json; do cmp "$f" "$OLDPWD/$f"; done
echo ALL_SINGLETON_RECURRENCE_CERTIFICATES_REPRODUCED
