#!/usr/bin/env bash
set -euo pipefail
S=$(cd "$(dirname "$0")" && pwd)
B=$(cd "$S/../.." && pwd)
cd "$S"
for f in log/*.accepted; do sha256sum -c --quiet "$f"; done
python3 tools/accepted.py > AUDIT.json
find . -type f ! -name CHECKPOINT-SHA256 ! -path '*/__pycache__/*' -print0 | sort -z | xargs -0 sha256sum > CHECKPOINT-SHA256
tar --exclude='__pycache__' -czf "$B/h3-band-2342-seal.tar.gz" -C "$S/.." BAND
sha256sum "$B/h3-band-2342-seal.tar.gz" CHECKPOINT-SHA256
