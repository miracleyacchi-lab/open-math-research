#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp)
trap 'rm -f "$tmp"' EXIT
python3 audit.py > "$tmp"
cmp verification.json "$tmp"
sha256sum -c SHA256SUMS
printf '%s\n' ALL_CYCLOTOMIC_PARITY_CONTROLS_REPRODUCED
if [[ -n "${LEAN_PROJECT:-}" ]] && command -v lake >/dev/null; then
  sourcefile="$PWD/CyclotomicParityArithmetic.lean"
  (cd "$LEAN_PROJECT" && lake env lean "$sourcefile")
else
  printf '%s\n' LEAN_NOT_RUN_SET_LEAN_PROJECT_TO_MATHLIB_PROJECT
fi
