#!/usr/bin/env bash
set -euo pipefail
B=${1:?workspace root}
S=${2:?stage}
P=${3:-/tmp/h3-case3a-d9-1015}
shift 3
L="$B/h3-recovery-tools/lean.lock"
export PATH="$B/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
export LEAN_PATH="$S/obj:$P/obj:/tmp/h3-case3a-odd-0959/obj:/tmp/h3-case3a-two-0941/obj:/tmp/h3-case3a-divisible-0925/obj:$B/h3-band-rehydrate/obj:$B/h3-third-legacy-exact/obj:${LEAN_PATH:-}"
export S B
cd "$B/h3-restored-v4"
for n in "$@"; do
  if [[ -s "$S/log/$n.accepted" ]]; then (cd "$S/src"; sha256sum -c --quiet "$S/log/$n.accepted"); continue; fi
  lake env flock -w 200 "$L" timeout 29 bash -c '
    set -euo pipefail
    n=$1
    cd "$S/src"
    if [[ -s "$S/log/$n.strict-ok" ]]; then
      sha256sum -c --quiet "$S/log/$n.strict-ok"
    else
      if [[ -s "$S/log/$n.strict" ]]; then cp -n "$S/log/$n.strict" "$S/log/$n.prior.strict" || true; fi
      awk "/^MemAvailable:/ {print \$2; exit}" /proc/meminfo > "$S/log/$n.strict.mem"
      test "$(cat "$S/log/$n.strict.mem")" -ge 4450000
      timeout 14 python3 "$B/h3-g9-third-exact/run-process-metrics.py" lean -j1 -M3350 -DwarningAsError=true -o "$S/obj/$n.olean" "$n.lean" > "$S/log/$n.strict" 2>&1
      if grep -E "sorryAx|Lean.ofReduceBool|native_decide|exit.: [1-9]" "$S/log/$n.strict"; then exit 1; fi
      sha256sum "$n.lean" "$S/obj/$n.olean" "$S/log/$n.strict" > "$S/log/$n.strict-ok"
    fi
    if [[ -s "$S/log/$n.kernel" ]]; then cp -n "$S/log/$n.kernel" "$S/log/$n.prior.kernel" || true; fi
    awk "/^MemAvailable:/ {print \$2; exit}" /proc/meminfo > "$S/log/$n.kernel.mem"
    test "$(cat "$S/log/$n.kernel.mem")" -ge 4450000
    timeout 13 python3 "$B/h3-g9-third-exact/run-process-metrics.py" leanchecker -v "$n" > "$S/log/$n.kernel" 2>&1
    if grep -E "sorryAx|Lean.ofReduceBool|native_decide|exit.: [1-9]" "$S/log/$n.kernel"; then exit 1; fi
    sha256sum "$n.lean" "$S/obj/$n.olean" "$S/log/$n.strict" "$S/log/$n.kernel" > "$S/log/$n.accepted"
    printf "PASS %s\n" "$n"
  ' _ "$n"
  sleep .25
done
