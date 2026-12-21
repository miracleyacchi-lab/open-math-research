#!/bin/bash
set -euo pipefail
B=$(realpath "${1:?workspace}")
D="$B/h3-publish-1248/Diagnostic/High"; R="$B/h3-publish-1226/Replay/High"
export PATH="$B/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
cd "$B/h3-restored-v4"
latest=$(cat "$B/h3-high-d7-frontier-1139.XjnO7N/inputs/ACTIVE-LEAN-PATH")
old=$(cat "$B/h3-high-latest-1104.iGrh7B/ACTIVE-LEAN-PATH")
export LEAN_PATH="$R/obj:$R/pins:$latest:$old:$(lake env printenv LEAN_PATH)"
(
flock -w 360 9
awk '/^MemAvailable:/ {exit $2<4450000?1:0}' /proc/meminfo
python "$B/h3-g29-rehydrate/run_timed.py" "$D/header.metrics" timeout 50 lean -j1 -M3350 -DwarningAsError=true -R "$D" "$D/ExactHeader1248.lean" > "$D/header.log" 2>&1
) 9<"$B/h3-recovery-tools/lean.lock"
