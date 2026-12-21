#!/usr/bin/env bash
if [[ -e "$2/STOP-ARM" ]]; then exit 0; fi
set -euo pipefail
B=${1:?workspace}; S=${2:?stage}; P=${3:?accepted numeric}; shift 3
export PATH="$B/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
export LEAN_PATH="$S/obj:/tmp/h3-d8-actual-1139/obj:$P/obj:/tmp/h3-d8-1104/obj:$B/h3-fivecore-poles/obj:$B/h3-g29-rehydrate/obj:$B/h3-band-rehydrate/obj"
export B S
cd "$B/h3-restored-v4"
for n in "$@"; do
  if [[ -s "$S/log/$n.accepted" ]]; then (cd "$S"; sha256sum -c --quiet "log/$n.accepted"); continue; fi
  lake env flock -w 135 "$B/h3-recovery-tools/lean.lock" timeout 41 bash -c '
    set -euo pipefail
    n=$1
    cd "$S"
    awk "/^MemAvailable:/ {print \$2; exit}" /proc/meminfo > "$S/log/$n.mem"
    test "$(cat "$S/log/$n.mem")" -ge 4450000
    timeout 22 python3 "$B/h3-g9-third-exact/run-process-metrics.py" lean -j1 -M3350 -DwarningAsError=true -o "$S/obj/$n.olean" "$n.lean" > "$S/log/$n.strict" 2>&1
    if grep -E "sorryAx|Lean.ofReduceBool|native_decide|exit.: [1-9]" "$S/log/$n.strict"; then exit 1; fi
    timeout 17 python3 "$B/h3-g9-third-exact/run-process-metrics.py" leanchecker -v "$n" > "$S/log/$n.kernel" 2>&1
    if grep -E "sorryAx|Lean.ofReduceBool|native_decide|exit.: [1-9]" "$S/log/$n.kernel"; then exit 1; fi
    sha256sum "$n.lean" "obj/$n.olean" "log/$n.strict" "log/$n.kernel" > "log/$n.accepted"
    cat "log/$n.strict" "log/$n.kernel"
  ' _ "$n" || { x=$?; cat "$S/log/$n.strict" 2>/dev/null || true; exit "$x"; }
done
