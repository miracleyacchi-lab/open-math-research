#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$(realpath "$0")")"
for r in log/*.accepted; do sha256sum -c --quiet "$r"; done
{
   sha256sum STATUS.ja.md NEXT.md INPUT-PINS *.py replay.sh seal.sh
   for r in log/*.accepted; do cat "$r"; sha256sum "$r"; done
   sha256sum log/*.diagnostic
} > SHA256SUMS
sha256sum SHA256SUMS
