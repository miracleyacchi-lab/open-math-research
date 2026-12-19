#!/usr/bin/env bash
# Usage: bash replay-portable.sh /path/to/open-math-research /path/to/empty-build/dir
# Requires the pinned Lean/mathlib cache and standard guarded scheduling.
set -euo pipefail
repo=$(realpath "$1")
out=$(realpath -m "$2")
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$out"
cd "$repo"
sha256sum --check "$here/PORTABLE-ARCHIVE-SHA256SUMS"
lake env bash -c '
set -euo pipefail
repo=$1; out=$2; here=$3
export LEAN_PATH="$out:$LEAN_PATH"
while IFS=$'"'"'\t'"'"' read -r kind module src; do
 srcroot="$repo"
 if test "$kind" = scratch; then srcroot="$here"; fi
 lean -j1 -M3350 -DwarningAsError=true -R "$(dirname "$srcroot/$src")" -o "$out/$module.olean" "$srcroot/$src" >"$out/$module.lean.log" 2>&1
 ! grep -Eq "sorryAx|Lean.ofReduceBool" "$out/$module.lean.log"
done < "$here/PORTABLE-SOURCE-ORDER.tsv"
leanchecker -v CenteredPlanBridgeAudit | tee "$out/CenteredPlanBridgeAudit.kernel.log"
' _ "$repo" "$out" "$here"
