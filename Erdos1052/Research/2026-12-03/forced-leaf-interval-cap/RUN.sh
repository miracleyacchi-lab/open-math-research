#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 audit.py > "$tmp/primary.json"
python3 verify.py > "$tmp/independent.json"
cmp verification.json "$tmp/primary.json"
cmp independent.json "$tmp/independent.json"
cmp "$tmp/primary.json" "$tmp/independent.json"
echo ALL_FORCED_LEAF_INTERVAL_CONTROLS_REPRODUCED
