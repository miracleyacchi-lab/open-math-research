#!/usr/bin/env bash
# Run from a checkout of the pinned research baseline with cached mathlib.
# Usage: /path/to/verify-checkpoint287.sh CoreFanCoflag285 [Module ...]
set -euo pipefail
packet=$(cd "$(dirname "$0")" && pwd)
test -f lean-toolchain || { echo 'Run from the pinned research checkout.' >&2; exit 1; }
test "$(cat lean-toolchain)" = "leanprover/lean4:v4.33.1" ||
  { echo 'Lean toolchain mismatch.' >&2; exit 1; }
test "$(git rev-parse HEAD)" = d367950139538e540e52769a5f49dd9bf3ef0db7 ||
  { echo 'Research base mismatch.' >&2; exit 1; }
(cd "$packet"; sha256sum --quiet -c VERIFIED-SOURCE-SHA256)
if [ "$#" -eq 0 ]; then
  set -- CoreFanCoflag285 CoreFanRecordDominance286 CoreFanMotionLift286
fi
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export CHECKPOINT_SRC="$packet/src" CHECKPOINT_OBJ="$tmp"
lake env bash -c '
  set -euo pipefail
  export LEAN_PATH="$CHECKPOINT_OBJ:$LEAN_PATH"
  verify() {
    local m=$1 s="$CHECKPOINT_SRC/$1.lean" o="$CHECKPOINT_OBJ/$1.olean" d
    if [ ! -f "$s" ]; then return; fi
    if [ -f "$o" ]; then return; fi
    while IFS= read -r d; do verify "$d"; done < <(
      awk '"'"'/^(public |private )?import / {for (i=1;i<=NF;i++) if ($i=="import") print $(i+1)}'"'"' "$s"
    )
    mkdir -p "$(dirname "$o")"
    if ! lean -j1 -M3350 -DwarningAsError=true -R "$CHECKPOINT_SRC" -o "$o" "$s" >"$o.log" 2>&1; then
      cat "$o.log"; return 1
    fi
    ! grep -Eq "sorryAx|Lean.ofReduceBool" "$o.log" || { cat "$o.log"; return 1; }
    leanchecker -v "$m"
  }
  for m in "$@"; do
    [ -f "$CHECKPOINT_SRC/$m.lean" ] || { echo "Missing source: $m" >&2; exit 1; }
    verify "$m"
  done
' _ "$@"
