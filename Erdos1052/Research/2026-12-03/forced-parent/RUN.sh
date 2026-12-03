#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT
python3 -I -S audit.py > "$w/verification.json"
python3 -I -S verify.py > "$w/independent.json"
cmp verification.json "$w/verification.json"
cmp independent.json "$w/independent.json"
echo ALL_FORCED_PARENT_CONTROLS_REPRODUCED
if [[ -n "${LEAN_PROJECT:-}" ]]; then
  root=$(pwd -P)
  cd "$LEAN_PROJECT"
  lake env lean "$root/ForcedParentArithmetic.lean" 2>&1 | tee "$w/lean.log"
  if grep -Eqi 'sorryAx|declaration uses .sorry.|^.*error:' "$w/lean.log"; then
    echo LEAN_AUDIT_FAILED >&2; exit 1
  fi
  echo LEAN_COMMAND_EXITED_SUCCESSFULLY_CHECK_PRINT_AXIOMS
else
  echo LEAN_NOT_RUN_SET_LEAN_PROJECT_TO_MATHLIB_PROJECT
fi
