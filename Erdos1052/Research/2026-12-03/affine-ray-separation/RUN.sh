#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
sha256sum -c SHA256SUMS
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
python audit.py > "$TMP/verification.json"
cmp verification.json "$TMP/verification.json"
python verify.py > "$TMP/independent.json"
cmp independent.json "$TMP/independent.json"
echo ALL_AFFINE_RAY_SEPARATION_CONTROLS_REPRODUCED
