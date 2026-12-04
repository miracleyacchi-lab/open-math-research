#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
python verify.py > "$T/verification.json"
cmp verification.json "$T/verification.json"
python independent.py > "$T/independent.json"
cmp independent.json "$T/independent.json"
echo 'CIRCULAR_PACKET_EXACT_REGRESSIONS_REPRODUCED'
