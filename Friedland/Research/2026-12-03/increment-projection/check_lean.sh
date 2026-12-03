#!/usr/bin/env bash
# Run from an existing Mathlib project with its pinned toolchain; no network setup.
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
if ! command -v lake >/dev/null 2>&1; then
  echo 'lake not found; compilation not performed' >&2
  exit 127
fi
lake env lean "$here/IncrementProjection.lean"
