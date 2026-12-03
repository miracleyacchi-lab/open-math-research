#!/usr/bin/env bash
set -euo pipefail
# Set MATHLIB_PROJECT to the existing project containing a pinned Mathlib.
# No repository access, installation, or update is performed by this script.
source_dir="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
project="${MATHLIB_PROJECT:-$HOME/open-math-agents}"
command -v lake >/dev/null || { echo 'LEAN_UNVERIFIED: lake not found'; exit 127; }
cd "$project"
lake env lean "$source_dir/GlobalMarginsArithmetic.lean"
printf '%s\n' 'ARITHMETIC_CANDIDATE_COMPILED (not a proof of the conjecture)'
