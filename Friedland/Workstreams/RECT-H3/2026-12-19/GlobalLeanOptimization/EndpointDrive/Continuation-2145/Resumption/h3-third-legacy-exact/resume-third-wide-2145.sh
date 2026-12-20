#!/usr/bin/env bash
set -euo pipefail
B=$1; W=$B/h3-third-legacy-exact; O=$W/wide-analytic-obj
export LEAN_PATH="$O:$W/obj:$B/h3-third-geometry-rehydrate/obj:$B/h3-durable-restart/obj:$B/h3-g29-rehydrate/obj:$B/h3-band-rehydrate/obj:$LEAN_PATH"
for m in EarlyBalancedParity100 EarlyThirdBalancedPointwise100 EarlyThirdAnalyticGrid100; do
  [[ -s "$O/$m.olean" ]] && continue
  sha=$(git hash-object "$W/src/$m.lean")
  echo "$m $sha (resume)"
  for pass in $(seq 1 5); do
    rc=0
    (
      flock -w 500 9 || exit 81
      [[ -s "$O/$m.olean" ]] && exit 0
      awk '/^MemAvailable:/ {exit $2<4450000?1:0}' /proc/meminfo || exit 81
      tmp="$O/.$m-$$.olean"; trap 'rm -f "$tmp"' EXIT
      timeout 120 lean -j1 -M3350 -DwarningAsError=true -R "$W/src" -o "$tmp" "$W/src/$m.lean"
      mv "$tmp" "$O/$m.olean"
    ) 9<"$B/h3-recovery-tools/lean.lock" || rc=$?
    case $rc in 0) echo "$m restored"; break;; 81) echo "$m guard waiting $pass"; sleep 20;; *) exit "$rc";; esac
  done
  [[ -s "$O/$m.olean" ]]
done
bash "$B/h3-sixone-eta-overlay/replay-official-after-third-wide-non-four.sh" "$B"
