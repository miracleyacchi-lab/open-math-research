#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname -- "$0")"
sha256sum -c SHA256SUMS
for name in hall_window centered; do
  python3 -E "source/$name.py" | diff -u "source/$name.log" -
  printf '%s: accepted, matched committed output\n' "$name"
done
