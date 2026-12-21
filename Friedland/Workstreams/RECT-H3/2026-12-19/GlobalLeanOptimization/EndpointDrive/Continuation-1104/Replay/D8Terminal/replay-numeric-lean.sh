#!/usr/bin/env bash
set -euo pipefail
B=${1:?workspace root}
S=${2:?certificate stage}
export PATH="$B/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
export LEAN_PATH="$S/obj:$B/h3-band-rehydrate/obj"
export B S
cd "$B/h3-restored-v4"
lake env flock -w 45 "$B/h3-recovery-tools/lean.lock" timeout 31 bash -c '
  set -euo pipefail
  n=BandD8TerminalNumeric1116
  cd "$S"
  awk "/^MemAvailable:/ {print \$2; exit}" /proc/meminfo > "$S/log/$n.mem"
  test "$(cat "$S/log/$n.mem")" -ge 4450000
  timeout 15 python3 "$B/h3-g9-third-exact/run-process-metrics.py" lean -j1 -M3350 -DwarningAsError=true -o "$S/obj/$n.olean" "$n.lean" > "$S/log/$n.strict" 2>&1
  if grep -E "sorryAx|Lean.ofReduceBool|native_decide|exit.: [1-9]" "$S/log/$n.strict"; then exit 1; fi
  timeout 14 python3 "$B/h3-g9-third-exact/run-process-metrics.py" leanchecker -v "$n" > "$S/log/$n.kernel" 2>&1
  if grep -E "sorryAx|Lean.ofReduceBool|native_decide|exit.: [1-9]" "$S/log/$n.kernel"; then exit 1; fi
  sha256sum "$n.lean" "obj/$n.olean" "log/$n.strict" "log/$n.kernel" > "log/$n.accepted"
  cat "log/$n.strict" "log/$n.kernel"
'
