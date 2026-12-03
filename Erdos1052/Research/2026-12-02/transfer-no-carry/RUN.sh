#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
out=$(mktemp)
check=$(mktemp)
trap 'rm -f "$out" "$check"' EXIT
python audit.py > "$out"
cmp "$out" result.json
python verify.py "$out" > "$check"
cmp "$check" verification.json
if command -v lean >/dev/null 2>&1; then
  echo 'Lean candidates supplied; use the pinned Mathlib project for compilation.'
else
  echo 'LEAN_NOT_AVAILABLE_NO_KERNEL_ACCEPTANCE_CLAIM'
fi
echo ALL_NO_CARRY_CERTIFICATES_REPRODUCED
