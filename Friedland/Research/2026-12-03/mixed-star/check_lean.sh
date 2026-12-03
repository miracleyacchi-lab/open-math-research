#!/usr/bin/env bash
set -euo pipefail
here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
if ! command -v lake >/dev/null; then echo 'UNVERIFIED: lake unavailable' >&2; exit 127; fi
# Run from the user's existing compatible Mathlib project. No GitHub fetch.
lake env lean "$here/MixedStar.lean"
