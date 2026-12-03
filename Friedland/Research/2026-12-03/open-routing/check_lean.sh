#!/usr/bin/env bash
set -euo pipefail
# Run from the already installed/pinned Lean project. No explicit Git operation.
DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
command -v lake >/dev/null || { echo 'LEAN_NOT_RUN: lake missing'; exit 127; }
[[ -f lean-toolchain ]] || { echo 'Run from the pinned Lean project root'; exit 2; }
lake env lean "$DIR/OpenRouting.lean"
