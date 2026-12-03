#!/usr/bin/env bash
set -euo pipefail
src="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)/CompatibleHessianArithmetic.lean"
command -v lake >/dev/null || { echo 'MISSING_LAKE'; exit 127; }
lake env lean "$src"
