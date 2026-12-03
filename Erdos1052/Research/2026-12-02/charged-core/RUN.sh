#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp)
trap 'rm -f "$tmp"' EXIT
python audit.py > "$tmp"
cmp verification.json "$tmp"
echo ALL_CHARGED_CORE_ARITHMETIC_CONTROLS_REPRODUCED
