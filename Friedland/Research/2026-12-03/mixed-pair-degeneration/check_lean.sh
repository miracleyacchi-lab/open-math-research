#!/usr/bin/env bash
set -euo pipefail
here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
if ! command -v lake >/dev/null; then echo 'UNVERIFIED: lake is unavailable' >&2; exit 127; fi
# Run from a compatible already-installed Mathlib project; does not fetch dependencies.
lake env lean "$here/MixedPairDegeneration.lean"
