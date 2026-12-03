#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python audit.py > "$tmp/result.json"
python verify.py "$tmp/result.json" > "$tmp/verification.json"
python ratio_audit.py > "$tmp/ratio_verification.json"
cmp result.json "$tmp/result.json"
cmp verification.json "$tmp/verification.json"
cmp ratio_verification.json "$tmp/ratio_verification.json"
echo ALL_EVEN_PACKET_RATIO_CERTIFICATES_REPRODUCED
