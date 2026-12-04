#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
python3 audit.py > "$t/verification.json"
python3 independent.py > "$t/independent.json"
cmp verification.json "$t/verification.json"
cmp independent.json "$t/independent.json"
echo ENTROPY_PACKET_EXACT_REGRESSIONS_REPRODUCED
