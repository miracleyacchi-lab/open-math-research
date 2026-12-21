#!/usr/bin/env bash
set -euo pipefail
D=$(cd "$(dirname "$0")" && pwd)
B=$(dirname "$D")
m=${1:?module}
label=${2:?phase}
cd "$B/h3-restored-v4"
export PATH="$B/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
(
  flock -w 180 9 || { echo "LOCK_TIMEOUT"; exit 75; }
  [[ "$(TZ=Asia/Tokyo date +%H:%M:%S)" < "20:29:01" ]] || { echo "CHECKPOINT_GATE"; exit 75; }
  awk '/^MemAvailable:/ {exit $2<4450000?1:0}' /proc/meminfo || { echo "MEMORY_GATE"; exit 75; }
  export LEAN_PATH=$(cat "$D/STRICT-LIVE-LEAN-PATH")
  python3 "$B/h3-g9-third-exact/run-process-metrics.py" timeout 22 lean -j1 -M3350 -DwarningAsError=true -R "$D" -o "$D/$m.olean" "$D/$m.lean" >"$D/$m.$label.strict.log" 2>&1 || { cat "$D/$m.$label.strict.log"; exit 1; }
  cat "$D/$m.$label.strict.log"
  export LEAN_PATH=$(cat "$D/K-LIVE-LEAN-PATH")
  python3 "$B/h3-g9-third-exact/run-process-metrics.py" timeout 17 leanchecker -v "$m" >"$D/$m.$label.kernel.log" 2>&1 || { cat "$D/$m.$label.kernel.log"; exit 1; }
  cat "$D/$m.$label.kernel.log"
  sha256sum "$D/$m.lean" "$D/$m.olean" "$D/$m.$label.strict.log" "$D/$m.$label.kernel.log"
) 9<"$B/h3-recovery-tools/lean.lock"
