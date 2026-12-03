#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
f=$(mktemp)
trap 'rm -f "$f"' EXIT
python3 audit.py > "$f"
cmp verification.json "$f"
echo EXACT_ARITHMETIC_CONTROLS_REPRODUCED
if command -v lake >/dev/null 2>&1 && [[ -n "${LEAN_PROJECT:-}" ]]; then
  (cd "$LEAN_PROJECT" && lake env lean "$(cd "$OLDPWD" && pwd)/SourceCurveArithmetic.lean")
else
  echo LEAN_NOT_RUN_SET_LEAN_PROJECT_TO_MATHLIB_PROJECT
fi
