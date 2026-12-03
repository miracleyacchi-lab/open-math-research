#!/usr/bin/env bash
# Run from this extracted directory. Pass the existing pinned local Lean project.
# Read/compile only; no GitHub, lake update, or source checkout changes.
set -euo pipefail
here="$(cd -- "$(dirname -- "$0")" && pwd)"
project="${1:-$HOME/open-math-agents}"
command -v lake >/dev/null || { echo 'lake not found'; exit 2; }
cd "$project"
echo '===== LOCAL VERSION ====='
lake env lean --version
if test -f lean-toolchain; then cat lean-toolchain; fi
# Temporary file with diagnostics; keep helpers separate from submission files.
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cp "$here/MultiSourceHall.lean" "$work/MultiSourceHallAudit.lean"
cat >> "$work/MultiSourceHallAudit.lean" <<'LEAN'
#print axioms FriedlandMultiSourceHall.strict_hall_of_disjoint_forbidden
#print axioms FriedlandMultiSourceHall.split_row_factor
#print axioms FriedlandMultiSourceHall.split_row_at_zero
#print axioms FriedlandMultiSourceHall.choose_pure_donors
#print axioms FriedlandMultiSourceHall.family_identities
LEAN
lake env lean "$work/MultiSourceHallAudit.lean"
# This is only a helper check, NOT the official conjecture acceptance gate.
echo 'MULTISOURCE_HALL_HELPERS_COMPILED; inspect axiom diagnostics separately'
