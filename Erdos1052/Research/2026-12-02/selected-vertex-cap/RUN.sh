#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
python audit.py > "$T/verification.json"
cmp verification.json "$T/verification.json"
python verify.py > "$T/independent.json"
cmp independent.json "$T/independent.json"
echo ALL_SELECTED_VERTEX_CAP_CERTIFICATES_REPRODUCED
