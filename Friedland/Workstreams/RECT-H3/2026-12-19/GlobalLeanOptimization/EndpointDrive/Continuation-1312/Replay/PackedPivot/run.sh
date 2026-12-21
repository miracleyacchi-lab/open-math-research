#!/bin/bash
set -euo pipefail
W=$(pwd); D="$W/h3-publish-1312/Diagnostic/PackedPivot"
S="$W/h3-publish-1312/Pending/PackedPivot"; mkdir -p "$D/obj"
m=BandCheckedLeftInverse1312
export PATH="$W/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
cd "$W/h3-restored-v4"
export LEAN_PATH="$D/obj:/tmp/h3-d8-1104/obj:$W/h3-band-1200/accepted/SelectedPivot:$W/h3-band-rehydrate/obj:$(lake env printenv LEAN_PATH)"
exec 9<"$W/h3-recovery-tools/lean.lock"; t=$(date +%s%N); flock -w 300 9
echo "wait_ms=$((($(date +%s%N)-t)/1000000))"
awk '/^MemAvailable:/ {exit $2<4450000?1:0}' /proc/meminfo
python3 "$W/h3-g29-rehydrate/run_timed.py" "$D/strict" timeout 45 lean -j1 -M3350 -DwarningAsError=true -R "$S" -o "$D/obj/$m.olean" "$S/$m.lean" >"$D/strict.log" 2>&1 || { cat "$D/strict.log"; exit 1; }
! grep -Eq 'sorryAx|Lean.ofReduceBool' "$D/strict.log"
awk '/^MemAvailable:/ {exit $2<4450000?1:0}' /proc/meminfo
python3 "$W/h3-g29-rehydrate/run_timed.py" "$D/kernel" timeout 45 leanchecker -v "$m" >"$D/kernel.log" 2>&1
sha256sum "$S/$m.lean" "$D/obj/$m.olean" "$D"/{strict,kernel,strict.log,kernel.log} > "$D/ACCEPTED-SHA256"
