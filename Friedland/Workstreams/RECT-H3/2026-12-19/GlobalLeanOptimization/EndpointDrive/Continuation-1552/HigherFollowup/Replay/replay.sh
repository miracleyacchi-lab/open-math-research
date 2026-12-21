#!/usr/bin/env bash
set -euo pipefail
D=$(cd "$(dirname "$0")" && pwd)
B=$(dirname "$D")
m=${1:?module}
phase=${2:?log-suffix}
P="$B/h3-durable-restart/sealed/HigherIndependentRawTwoMark-b2081278ec6e87e56a43cd3434b478ea2e4acb65b6d131da99fd42957df12803"
cd "$B/h3-restored-v4"
export PATH="$B/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
export LEAN_PATH="$D:$B/h3-case3a-0925.v4sntP/obj:$B/h3-publish-1331/Verified/HigherSlots:$B/h3-higher-2348/obj:$B/h3-higher-1552:$B/h3-higher-1522:$B/h3-higher-1445:$B/h3-higher-1422:$B/h3-higher-1353:$B/h3-higher-1312:$B/h3-higher-1248:$B/h3-higher-1226:$B/h3-higher-1159:$B/h3-higher-1104:$B/h3-higher-0959:$B/h3-higher-0941:$P:$P/inputs:$B/h3-higher-0004/obj:$B/h3-spine-2247/obj:$B/h3-shared-spine-arithmetic/obj:$B/h3-durable-restart/obj:$B/h3-fivecore-poles/obj:$B/h3-g29-rehydrate/obj:$B/h3-third-legacy-exact/obj:$PWD/.lake/build/lib/lean:$(printf '%s:' "$PWD"/.lake/packages/*/.lake/build/lib/lean)"
(
  flock -w 180 9 || { echo "$m LOCK_TIMEOUT"; exit 75; }
  awk '/^MemAvailable:/ {exit $2<4450000?1:0}' /proc/meminfo || { echo "$m MEMORY_GATE"; exit 75; }
  if python3 "$B/h3-g9-third-exact/run-process-metrics.py" timeout 22 lean -j1 -M3350 -DwarningAsError=true -R "$D" -o "$D/$m.olean" "$D/$m.lean" >"$D/$m.$phase.strict.log" 2>&1; then
    cat "$D/$m.$phase.strict.log"
  else
    status=$?
    cat "$D/$m.$phase.strict.log"
    exit "$status"
  fi
  if python3 "$B/h3-g9-third-exact/run-process-metrics.py" timeout 40 leanchecker -v "$m" >"$D/$m.$phase.kernel.log" 2>&1; then
    cat "$D/$m.$phase.kernel.log"
  else
    status=$?
    cat "$D/$m.$phase.kernel.log"
    exit "$status"
  fi
  sha256sum "$D/$m.lean" "$D/$m.olean" "$D/$m.$phase.strict.log" "$D/$m.$phase.kernel.log"
) 9<"$B/h3-recovery-tools/lean.lock"
