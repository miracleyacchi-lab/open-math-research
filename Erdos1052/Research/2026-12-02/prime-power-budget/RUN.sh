#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
TMP=$(mktemp -d)
trap 'rm -rf "$TMP"' EXIT
python audit.py > "$TMP/result.json"
cmp result.json "$TMP/result.json"
python verify.py "$TMP/result.json" > "$TMP/verification.json"
cmp verification.json "$TMP/verification.json"
echo ALL_PRIME_POWER_BUDGET_CERTIFICATES_REPRODUCED
