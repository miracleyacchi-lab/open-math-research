#!/usr/bin/env bash
set -euo pipefail
here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
# Run from an already installed compatible Mathlib project; no network.
command -v lake >/dev/null || { echo 'lake missing; Lean not verified' >&2; exit 127; }
lake env lean "$here/MixedGraph.lean"
