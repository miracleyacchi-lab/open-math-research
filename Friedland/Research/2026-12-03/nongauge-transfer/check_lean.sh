#!/usr/bin/env bash
set -euo pipefail
# Run from your existing pinned Lean/mathlib project root.
# Example: bash /path/to/friedland-nongauge-transfer-20261203/check_lean.sh
HERE="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
if ! command -v lake >/dev/null; then
  echo 'Lean/lake not installed in PATH; no compilation performed.' >&2
  exit 127
fi
lake env lean "$HERE/NonGaugeTransfer.lean"
