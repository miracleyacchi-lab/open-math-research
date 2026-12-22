#!/bin/bash
# Read-only declaration dependency metadata; does not replay theorem bodies.
set -euo pipefail
R=$(pwd -P); D="$R/h3-root-1741/DeclDeps"; T="$R/h3-toolchain-0330"; BIN="$T/lean-4.33.1-linux/bin"; OPS="$R/h3-publish-0330/Operations"
for f in "$D"/Batch-*.tsv; do
 [ ! -e "$D/STOP" ] || exit 0
 raw="${f%.tsv}.raw"
 [ ! -e "$raw" ] || continue
 (
  exec 9>>"$T/h3-lean.lock"; flock -E 75 -w 120 9
  awk '/^MemAvailable:/ {found=1; if($2<4450000)bad=1} END{exit !found||bad}' /proc/meminfo
  python3 "$OPS/process_metrics.py" timeout 22 "$BIN/lean" -j1 -M3350 -DwarningAsError=true --run "$D/InspectDeclDeps1741.lean" "$f" > "$raw.tmp"
  test "$(grep -c '^M' "$raw.tmp")" = "$(wc -l < "$f")"
  mv "$raw.tmp" "$raw"
  printf '%s\t%s\t%s\n' "$(basename "$f")" "$(grep -c '^D' "$raw")" "$(tail -1 "$raw")" >> "$D/MEASURED.tsv"
 )
 # Give the proof queue a chance to enter the single lock.
 sleep 0.3
done
