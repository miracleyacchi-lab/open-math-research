#!/usr/bin/env bash
set -euo pipefail
B=$(cd "$(dirname "$0")/.." && pwd)
D="$B/h3-high-monomial-1159"
export PATH="$B/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
cd "$B/h3-restored-v4"
lake env bash -c '
D="$1"; B="$2"; m=SharedSpineSchubertEliminateLight1159
export LEAN_PATH="$D/obj:$LEAN_PATH"
(
 flock -w 600 9 || exit 19
 awk "/^MemAvailable:/ {exit \$2<4450000?1:0}" /proc/meminfo || exit 18
 python3 "$B/h3-g29-rehydrate/run_timed.py" "$D/logs/strict" timeout 100 lean -j1 -M3350 -DwarningAsError=true -R "$D" -o "$D/obj/$m.olean" "$D/$m.lean" >"$D/logs/strict.log" 2>&1
 s=$?; echo strict-exit=$s >> "$D/logs/strict.log"
 if [[ $s == 0 ]]; then
   python3 "$B/h3-g29-rehydrate/run_timed.py" "$D/logs/kernel" timeout 100 leanchecker -v "$m" > "$D/logs/kernel.log" 2>&1
   k=$?; echo kernel-exit=$k >> "$D/logs/kernel.log"
   exit "$k"
 fi
 cat "$D/logs/strict.log"; exit "$s"
) 9<"$B/h3-recovery-tools/lean.lock"
' _ "$D" "$B"
