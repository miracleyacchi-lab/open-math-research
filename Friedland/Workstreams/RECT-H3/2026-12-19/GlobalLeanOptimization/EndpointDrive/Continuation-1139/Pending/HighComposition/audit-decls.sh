#!/usr/bin/env bash
set -euo pipefail
B=$(realpath "${1:?workspace}")
D=$(cd "$(dirname "$0")" && pwd)
A=$B/h3-high-latest-1104.iGrh7B
export PATH="$B/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
IFS= read -r path <"$A/ACTIVE-LEAN-PATH"
export LEAN_PATH="$path"
printf '%s  %s\n' 06a18e93dfbb52562bcdc5b7a3848d228f820388770c5e4d5b83af3d51155e16 \
 "$B/h3-case3a-0925.v4sntP/obj/Case3aValidMinimum0925.olean" | sha256sum -c --quiet
if ! flock -n "$B/h3-recovery-tools/lean.lock" -c true; then echo "guard busy; no audit"; exit 75; fi
lease () (
 exec 9<"$B/h3-recovery-tools/lean.lock"
 flock -w 8 9 || exit 75
 mem=$(awk '/^MemAvailable:/ {print $2;exit}' /proc/meminfo)
 [[ "$mem" -ge 4450000 ]] || exit 75
 cd "$B/h3-restored-v4"
 timeout 40 python3 "$B/h3-g9-third-exact/run-process-metrics.py" lake env lean -j1 -M3350 -DwarningAsError=true \
  --run "$D/HighDeclarationAudit1139.lean" Case3aValidMinimum0925 \
  RectangularH3.Backwards107.valid_case3a_high_split_minimum_0925
)
lease
