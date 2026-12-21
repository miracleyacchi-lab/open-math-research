#!/usr/bin/env bash
set -euo pipefail
B=$1; shift; S=$(cd "$(dirname "$0")" && pwd)
export PATH="$B/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
export LEAN_PATH="$S/obj:$B/h3-x2physical-0245-k-merged:$B/h3-publish-0203/X2Leading/obj:$B/h3-publish-0203/Geometry/obj:$B/h3-publish-0134/Geometry/obj:$B/h3-publish-0203/Central/obj:$B/h3-publish-0134/Central/obj:$B/h3-publish-0134/X1/obj:$B/h3-publish-0113/X1/obj:$B/h3-publish-0113/Audit/obj:$(cat "$B/h3-general-2320/K-LEAN-PATH")"
export B S
cd "$B/h3-restored-v4"
printf "%s\t%s\n" "$(date -u +%FT%TZ)" "$*" >> "$S/queue.tsv"
lake env flock -E 75 -w 135 "$B/h3-recovery-tools/lean.lock" timeout 41 bash -c '
set -euo pipefail
export LEAN_PATH="$S/obj:$B/h3-x2physical-0245-k-merged:$LEAN_PATH"
[[ "$(date +%s)" -lt "$(cat "$S/CHECKPOINT-CUTOFF")" ]] || exit 4
cd "$S"
for n in "$@"; do
  if [[ -s log/$n.accepted ]]; then sha256sum -c --quiet "log/$n.accepted"; continue; fi
  awk "/^MemAvailable:/ {print \$2;exit}" /proc/meminfo > "log/$n.mem"
  test "$(cat "log/$n.mem")" -ge 4450000
  timeout 22 python3 "$B/h3-g9-third-exact/run-process-metrics.py" lean -j1 -M3350 -DwarningAsError=true -o "obj/$n.olean" "$n.lean" >"log/$n.strict" 2>&1
  timeout 17 python3 "$B/h3-g9-third-exact/run-process-metrics.py" leanchecker -v "$n" >"log/$n.kernel" 2>&1
  if grep -E "sorryAx|Lean.ofReduceBool|native_decide|exit.: [1-9]" "log/$n.strict" "log/$n.kernel"; then exit 1; fi
  sha256sum "$n.lean" "obj/$n.olean" "log/$n.strict" "log/$n.kernel" > "log/$n.accepted"
  cat "log/$n.strict" "log/$n.kernel"
done
' _ "$@"
