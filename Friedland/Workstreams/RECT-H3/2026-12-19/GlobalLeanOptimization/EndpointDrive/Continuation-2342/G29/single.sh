#!/bin/bash
set -euo pipefail
base="$PWD/h3-publish-2342/G29"
tools="$PWD/h3-recovery-tools"
m="$1"
if [[ "$m" =~ ^G29OneTargetLiteralFill([0-9]+)$ ]]; then
  i=${BASH_REMATCH[1]}
  if [[ -f "$base/log/$m.pair-tried" ]]; then
    echo "$m already attempted under fixed pair lease; see exact receipt/log"
    exit 0
  fi
  if (( i>=5 && i<24 && i%2==1 )) && [[ ! -s "$base/log/$m.accepted" ]]; then
    j=$((i+1))
    mm=G29OneTargetLiteralFill$j
    cutoff() { (( $(date +%s) < $(cat "$base/CHECKPOINT-CUTOFF") )); }
    cutoff || exit 75
    begin=$(date +%s%N)
    exec 9<"$tools/lean.lock"
    flock -w 180 9
    until awk '/^MemAvailable:/ {exit $2<4450000?1:0}' /proc/meminfo; do flock -u 9; sleep 12; flock -w 180 9; done
    cutoff || exit 75
    first=$(date +%s%N)
    rc=0
    G29_PAIRED_HELD=1 G29_PAIRED_WAIT_MS="$(( (first-begin)/1000000 ))" bash "$base/one-check.sh" "$m" || rc=$?
    now=$(date +%s%N)
    if (( rc == 0 && (now-first)/1000000 < 10000 )) && cutoff &&
        awk '/^MemAvailable:/ {exit $2<4450000?1:0}' /proc/meminfo; then
      touch "$base/log/$mm.pair-tried"
      G29_PAIRED_HELD=1 G29_PAIRED_WAIT_MS=0 bash "$base/one-check.sh" "$mm" || echo "$mm nonaccepted in pair; not replayed"
    fi
    last=$(date +%s%N)
    printf 'pair i=%s j=%s wait_ms=%s actual_hold_ms=%s\n' "$i" "$j" "$(( (first-begin)/1000000 ))" "$(( (last-first)/1000000 ))" >> "$base/PAIR-LEASES.log"
    flock -u 9
    exit "$rc"
  fi
fi
exec bash "$base/one-check.sh" "$m"
