#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
out=$(mktemp)
trap 'rm -f "$out"' EXIT
python3 audit.py > "$out"
cmp "$out" verification.json
echo BINARY_PACKET_EXACT_CONTROLS_REPRODUCED
if [[ -n "${LEAN_PROJECT:-}" ]]; then
  p=$(realpath BinaryPacketArithmetic.lean)
  (cd "$LEAN_PROJECT" && lake env lean "$p")
else
  echo LEAN_NOT_RUN_SET_LEAN_PROJECT_TO_MATHLIB_PROJECT
fi
