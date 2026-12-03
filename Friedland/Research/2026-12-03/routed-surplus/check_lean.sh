#!/usr/bin/env bash
set -euo pipefail
# From the already installed and pinned local Mathlib project. No git commands.
HERE="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
if ! command -v lake >/dev/null; then
  echo 'No lake executable: no Lean compilation performed.' >&2
  exit 127
fi
lake env lean "$HERE/RoutedSurplus.lean" 2>&1 | tee "$HERE/lean_check.log"
