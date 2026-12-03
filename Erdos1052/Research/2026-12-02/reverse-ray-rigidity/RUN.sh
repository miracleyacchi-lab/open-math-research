#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
a=$(mktemp); b=$(mktemp)
trap 'rm -f "$a" "$b"' EXIT
python audit.py > "$a"
cmp "$a" verification.json
python verify.py > "$b"
cmp "$b" independent.json
echo ALL_REVERSE_RAY_CERTIFICATES_REPRODUCED
