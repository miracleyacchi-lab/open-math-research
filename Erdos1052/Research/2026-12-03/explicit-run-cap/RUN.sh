#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python audit.py > "$tmp/audit.json"
python verify.py > "$tmp/verify.json"
cmp verification.json "$tmp/audit.json"
cmp independent.json "$tmp/verify.json"
cmp "$tmp/audit.json" "$tmp/verify.json"
echo ALL_EXPLICIT_RUN_CAP_CONTROLS_REPRODUCED
