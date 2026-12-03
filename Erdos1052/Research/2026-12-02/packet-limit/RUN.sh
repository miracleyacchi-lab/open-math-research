#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp)
trap 'rm -f "$tmp"' EXIT
python audit.py > "$tmp"
cmp verification.json "$tmp"
printf '%s\n' 'EXACT_PACKET_LIMIT_CONTROLS_REPRODUCED'
