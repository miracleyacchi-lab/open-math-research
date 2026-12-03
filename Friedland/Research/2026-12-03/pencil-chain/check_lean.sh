#!/usr/bin/env bash
set -euo pipefail
here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
# Run from an existing compatible Mathlib project. No fetch or network commands.
command -v lake >/dev/null || { echo 'lake missing; Lean not verified' >&2; exit 127; }
lake env lean "$here/PencilChain.lean"
