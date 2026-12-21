#!/bin/bash
set -euo pipefail
W=$(pwd)
S="$W/h3-publish-1248/Pending/D8FixedTrace"
D="$W/h3-publish-1248/Diagnostic/D8FixedTrace"
O="$D/obj"; mkdir -p "$O"
export PATH="$W/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
cd "$W/h3-restored-v4"
p="$(lake env printenv LEAN_PATH)"
export LEAN_PATH="$O:/tmp/h3-d8-local-1159/obj:/tmp/h3-d8-actual-1139/obj:/tmp/h3-d8-terminal-1116/obj:/tmp/h3-d8-1104/obj:$W/h3-fivecore-poles/obj:$W/h3-g29-rehydrate/obj:$W/h3-band-rehydrate/obj:$p"
for m in "$@"; do
  (
    exec 9<"$W/h3-recovery-tools/lean.lock"
    s=$(date +%s%N)
    flock -w 350 9
    echo "module=$m wait_ms=$((($(date +%s%N)-s)/1000000))"
    awk '/^MemAvailable:/ {exit $2<4450000?1:0}' /proc/meminfo
    python3 "$W/h3-g29-rehydrate/run_timed.py" "$D/$m.strict" timeout 50 lean -j1 -M3350 -DwarningAsError=true -R "$S" -o "$O/$m.olean" "$S/$m.lean" >"$D/$m.strict.log" 2>&1 || { cat "$D/$m.strict.log"; exit 1; }
    if grep -Eq 'sorryAx|Lean.ofReduceBool' "$D/$m.strict.log"; then exit 2; fi
    awk '/^MemAvailable:/ {exit $2<4450000?1:0}' /proc/meminfo
    python3 "$W/h3-g29-rehydrate/run_timed.py" "$D/$m.kernel" timeout 50 leanchecker -v "$m" >"$D/$m.kernel.log" 2>&1 || { cat "$D/$m.kernel.log"; exit 1; }
    sha256sum "$S/$m.lean" "$O/$m.olean" "$D/$m.strict" "$D/$m.kernel" "$D/$m.strict.log" "$D/$m.kernel.log" >"$D/$m.accepted.sha256"
    echo "accepted $m"
  )
done
