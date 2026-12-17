#!/usr/bin/env bash
set -euo pipefail
# LEAN_PATH should already point to the pinned Mathlib and package oleans.
root=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$1" && pwd)
mkdir -p "$2"
work=$(cd "$2" && pwd)
mkdir -p "$work/"{src,obj,logs}
python3 "$root/restore_pinned.py" "$repo" "$work/src"
cd "$work"
export LEAN_PATH="$PWD/obj:${LEAN_PATH:-}"
while read -r m; do
  [[ -s "obj/$m.olean" && "obj/$m.olean" -nt "src/$m.lean" ]] && continue
  mem=$(awk '$1=="MemAvailable:"{print $2}' /proc/meminfo)
  (( mem >= 4450000 )) || { echo "Memory guard deferred $m"; exit 85; }
  timeout -k2 180 lean -M3350 -j1 -DwarningAsError=true --root=src \
    -o "obj/$m.olean" "src/$m.lean" >"logs/$m.log" 2>&1 ||
    { cat "logs/$m.log"; exit 1; }
done < "$root/ORDER"
leanchecker -v EarlyCanonicalPurePhysical101 | tee logs/EarlyCanonicalPurePhysical101.kernel.log
