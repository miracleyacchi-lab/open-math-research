#!/usr/bin/env sh
set -eu
cd "$(dirname "$0")"
a=$(mktemp); b=$(mktemp)
trap 'rm -f "$a" "$b"' EXIT
sha256sum -c SHA256SUMS
python3 audit.py > "$a"
cmp audit.json "$a"
python3 independent.py > "$b"
cmp independent.json "$b"
echo ALL_LOG_BAND_CERTIFICATES_REPRODUCED
