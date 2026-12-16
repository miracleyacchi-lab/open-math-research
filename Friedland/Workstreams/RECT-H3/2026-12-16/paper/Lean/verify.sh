#!/usr/bin/env bash
# Usage: bash verify.sh /path/to/the/pinned/mathlib4
set -euo pipefail
if [[ $# != 1 ]]; then echo "Pass the pinned Mathlib checkout directory." >&2; exit 2; fi
root=$(cd "$(dirname "$0")" && pwd)
mathlib=$(cd "$1" && pwd)
pin=0df444a360eaa60ab8c11dca51a86af692955474
if [[ $(git -C "$mathlib" rev-parse HEAD) != "$pin" ]]; then
  printf '%s\n' "Expected Mathlib commit $pin" >&2
  exit 2
fi
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build"
cd "$mathlib"
version=$(lake env lean --version)
case "$version" in
  'Lean (version 4.33.1,'*) ;;
  *) printf '%s\n' "Expected Lean v4.33.1; got $version" >&2; exit 2 ;;
esac
printf '%s\n' "$version"
for module in Coverage GridBase Target Plateau QuotientCore TransportBudget; do
  printf 'CHECK %s\n' "$module"
  lake env lean -DwarningAsError=true --root="$root" \
    -o "$build/$module.olean" "$root/$module.lean"
done
printf '%s\n' 'PASS six modules; official_of_paper_inputs is conditional on the geometric inputs.'
