#!/usr/bin/env bash
set -euo pipefail
B=$1; A=$B/h3-shared-spine-arithmetic; T=$B/h3-g29-rehydrate/run_timed.py; M=SharedSpineActualMaximalMark
export LEAN_PATH="$A/obj:$LEAN_PATH"
(
  flock -w 500 9
  awk '/^MemAvailable:/ {exit $2<4450000?1:0}' /proc/meminfo
  python3 "$T" "$A/log/$M.strict" timeout 60 lean -j1 -M3350 -DwarningAsError=true -R "$A" -o "$A/obj/$M.olean" "$A/$M.lean" > "$A/log/$M.strict.log" 2>&1
  ! grep -Eq "sorryAx|Lean.ofReduceBool" "$A/log/$M.strict.log"
  python3 "$T" "$A/log/$M.kernel" timeout 60 leanchecker -v "$M" > "$A/log/$M.kernel.log" 2>&1
) 9<"$B/h3-recovery-tools/lean.lock"
