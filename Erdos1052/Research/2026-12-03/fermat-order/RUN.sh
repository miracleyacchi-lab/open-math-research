#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
a=$(mktemp); b=$(mktemp)
trap 'rm -f "$a" "$b"' EXIT
python3 audit.py > "$a"
python3 verify.py > "$b"
cmp verification.json "$a"
cmp independent.json "$b"
sha256sum -c SHA256SUMS
printf '%s\n' ALL_FERMAT_ORDER_CONTROLS_REPRODUCED
if [[ -n "${LEAN_PROJECT:-}" ]] && command -v lake >/dev/null; then
    f="$PWD/FermatOrderArithmetic.lean"
    (cd "$LEAN_PROJECT" && lake env lean "$f")
else
    printf '%s\n' LEAN_NOT_RUN_SET_LEAN_PROJECT_TO_MATHLIB_PROJECT
fi
