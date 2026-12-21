#!/usr/bin/env bash
set -euo pipefail
B=${1:?workspace root}
S=${2:?stage}
O=${3:-/tmp/h3-case3a-odd-0959}
P=${4:-/tmp/h3-case3a-divisible-0925}
N=${5:-/tmp/h3-case3a-two-0941}
shift 5
L="$B/h3-recovery-tools/lean.lock"
export PATH="$B/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
export LEAN_PATH="$S/obj:$O/obj:$N/obj:$P/obj:$B/h3-band-rehydrate/obj:$B/h3-third-legacy-exact/obj:${LEAN_PATH:-}"
export S B
cd "$B/h3-restored-v4"
for n in "$@"; do
   if [[ -s "$S/log/$n.accepted" ]]; then (cd "$S/src"; sha256sum -c --quiet "$S/log/$n.accepted"); continue; fi
   lake env flock -w 180 "$L" bash -c '
     set -euo pipefail
     n=$1
     cd "$S/src"
     awk "/^MemAvailable:/ {print \$2; exit}" /proc/meminfo > "$S/log/$n.mem"
     test "$(cat "$S/log/$n.mem")" -ge 4450000
     timeout 130 python3 "$B/h3-g9-third-exact/run-process-metrics.py" lean -j2 -M3350 -DwarningAsError=true -o "$S/obj/$n.olean" "$n.lean" > "$S/log/$n.strict" 2>&1
     timeout 130 python3 "$B/h3-g9-third-exact/run-process-metrics.py" leanchecker -v "$n" > "$S/log/$n.kernel" 2>&1
     grep -E "sorryAx|Lean.ofReduceBool|native_decide|exit.: [1-9]" "$S/log/$n.strict" "$S/log/$n.kernel" && exit 1 || true
     sha256sum "$n.lean" "$S/obj/$n.olean" "$S/log/$n.strict" "$S/log/$n.kernel" > "$S/log/$n.accepted"
     printf "PASS %s\n" "$n"
   ' _ "$n"
done
