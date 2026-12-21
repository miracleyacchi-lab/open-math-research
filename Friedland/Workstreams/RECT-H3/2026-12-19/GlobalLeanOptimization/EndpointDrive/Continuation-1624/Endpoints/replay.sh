#!/usr/bin/env bash
set -euo pipefail
B=$(realpath "${1:?workspace root}")
S=$(dirname "$(realpath "$0")")
n=${2:-BandPilotScope1624}
active=/tmp/h3-case3a-d7-official-1104-MiZuhZ/ACTIVE-LEAN-PATH
export LEAN_PATH="$S/obj:$B/h3-publish-1552/Endpoints/obj:$(cat "$active")"
export PATH="$B/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
mkdir -p "$S/obj" "$S/log"
if [[ -s "$S/log/$n.accepted" ]]; then
  (cd "$S"; sha256sum -c "log/$n.accepted")
  exit
fi
cd "$B/h3-restored-v4"
lake env bash -c '
  set -euo pipefail
  B=$1; S=$2; n=$3
  cd "$S"
  start=$(date +%s%N)
  exec 9<"$B/h3-recovery-tools/lean.lock"
  flock -E 75 -w 125 -x 9
  awk "/^MemAvailable:/ {print \$2; exit}" /proc/meminfo >"log/$n.memory-floor"
  test "$(cat "log/$n.memory-floor")" -ge 4450000
  echo "$(( $(date +%s%N) - start ))" >"log/$n.lock-wait-ns"
  timeout 22 python3 "$B/h3-g9-third-exact/run-process-metrics.py" lean -j1 -M3350 -DwarningAsError=true -o "obj/$n.olean" "$n.lean" >"log/$n.strict" 2>&1 || { cat "log/$n.strict"; exit 1; }
  timeout 17 python3 "$B/h3-g9-third-exact/run-process-metrics.py" leanchecker -v "$n" >"log/$n.kernel" 2>&1 || { cat "log/$n.kernel"; exit 1; }
  if grep -E "sorryAx|Lean.ofReduceBool|native_decide" "log/$n.strict" "log/$n.kernel"; then exit 1; fi
  sha256sum "$n.lean" "obj/$n.olean" "log/$n.strict" "log/$n.kernel" >"log/$n.accepted"
  cat "log/$n.strict" "log/$n.kernel"
' _ "$B" "$S" "$n"
