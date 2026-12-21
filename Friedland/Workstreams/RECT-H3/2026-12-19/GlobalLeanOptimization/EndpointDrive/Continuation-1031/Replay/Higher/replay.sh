#!/usr/bin/env bash
set -euo pipefail
B=$(realpath "${1:?workspace root}")
D=$(cd "$(dirname "$0")" && pwd); m=${2:?module}
P="$B/h3-durable-restart/sealed/HigherIndependentRawTwoMark-b2081278ec6e87e56a43cd3434b478ea2e4acb65b6d131da99fd42957df12803"
cd "$B/h3-restored-v4"
export PATH="$B/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
export LEAN_PATH="$D:$B/h3-higher-1015:$P:$P/inputs:$B/h3-shared-spine-arithmetic/obj:$B/h3-higher-0004/obj:$B/h3-spine-2247/obj:$B/h3-durable-restart/obj:$B/h3-higher-0925:$B/h3-higher-0941:$B/h3-fivecore-poles/obj:$B/h3-g29-rehydrate/obj:$B/h3-third-legacy-exact/obj:$PWD/.lake/build/lib/lean:$(printf '%s:' "$PWD"/.lake/packages/*/.lake/build/lib/lean)"
( flock -w 180 9
  awk '/^MemAvailable:/ {exit $2<4450000?1:0}' /proc/meminfo
  python3 "$B/h3-g9-third-exact/run-process-metrics.py" timeout 45 lean -j1 -M3350 -DwarningAsError=true -R "$D" -o "$D/$m.olean" "$D/$m.lean" >"$D/$m.strict.log" 2>&1
  python3 "$B/h3-g9-third-exact/run-process-metrics.py" timeout 45 leanchecker -v "$m" >"$D/$m.kernel.log" 2>&1
) 9<"$B/h3-recovery-tools/lean.lock"
