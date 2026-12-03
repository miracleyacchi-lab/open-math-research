#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python audit.py > "$tmp/verification.json"
cmp verification.json "$tmp/verification.json"
python verify.py > "$tmp/independent.json"
cmp independent.json "$tmp/independent.json"
sha256sum -c SHA256SUMS
printf '%s\n' ALL_INTERMEDIATE_CUT_CERTIFICATES_REPRODUCED
