#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
python3 audit_bounds.py > "$tmp/verification.json"
cmp verification.json "$tmp/verification.json"
python3 five_forest_search.py $(seq 1 15) > "$tmp/forest_results.jsonl"
cmp forest_results.jsonl "$tmp/forest_results.jsonl"
python3 verify_forest.py > "$tmp/forest_independent.json"
cmp forest_independent.json "$tmp/forest_independent.json"
echo ALL_EXPLICIT_BOUNDS_AND_FIXED_TRANSFER_CONTROLS_REPRODUCED
if command -v lean >/dev/null 2>&1 && [[ -n "${LEAN_PROJECT:-}" ]]; then
  here=$PWD; (cd "$LEAN_PROJECT" && lake env lean "$here/ExplicitBoundsArithmetic.lean")
else
  echo LEAN_NOT_RUN_SET_LEAN_PROJECT_TO_MATHLIB_PROJECT
fi
