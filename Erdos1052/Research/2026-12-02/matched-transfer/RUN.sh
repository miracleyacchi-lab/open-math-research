#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
sha256sum -c SHA256SUMS
x=$(mktemp); y=$(mktemp)
trap 'rm -f "$x" "$y"' EXIT
python audit.py > "$x"
python verify.py > "$y"
cmp "$x" verification.json
cmp "$y" independent.json
echo ALL_MATCHED_TRANSFER_CONTROLS_REPRODUCED
