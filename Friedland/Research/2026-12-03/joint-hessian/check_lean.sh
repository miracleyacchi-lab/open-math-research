#!/usr/bin/env bash
set -euo pipefail
src="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)/JointHessianArithmetic.lean"
# Run from the root of an EXISTING compatible Lean/Mathlib project.
command -v lake >/dev/null || { echo 'MISSING_LAKE'; exit 127; }
lake env lean "$src"
