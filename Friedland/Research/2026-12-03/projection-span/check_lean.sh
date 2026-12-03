#!/usr/bin/env bash
# Optional local check in an already provisioned MSYS2 UCRT64 Lean project.
# No git fetch/push, no PR, no changes to the source repository.
set -euo pipefail
here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
repo="${1:-$HOME/open-math-agents}"
command -v lake >/dev/null || { echo 'LEAN_ENVIRONMENT_MISSING'; exit 2; }
cd "$repo"
test -f lean-toolchain && test -d .lake/packages/mathlib || { echo 'EXISTING_PROJECT_OR_MATHLIB_MISSING'; exit 2; }
# Separate temporary audit file, not the candidate intended for lint/submission.
tmp="$(mktemp -d "$here/lean-audit.XXXXXXXX")"
audit="$tmp/ProjectionSpanAudit.lean"
trap 'rm -f -- "$audit"; rmdir -- "$tmp"' EXIT
cat "$here/ProjectionSpan.lean" > "$audit"
cat >> "$audit" <<'LEAN'
#print axioms FriedlandProjectionSpan.span_image_eq_map_span
#print axioms FriedlandProjectionSpan.separated_pivots_coefficients_zero
#print axioms FriedlandProjectionSpan.hall_of_disjoint_forbidden
#print axioms FriedlandProjectionSpan.family_arithmetic
LEAN
lake env lean --version
lake env lean "$audit"
echo 'LOCAL_HELPER_LEAN_CHECK_EXIT_0 (not a check of the original conjecture)'
