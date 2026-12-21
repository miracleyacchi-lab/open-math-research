#!/bin/bash
set -euo pipefail
B=$PWD; D="$B/h3-publish-1422/G29Physical"; P="$B/h3-publish-1353/G29Physical"; S="$B/h3-g29-rehydrate"
m=${1:?module}
test -f "$P/log/G29Small67Tail0.accepted"
sha256sum -c --quiet "$P/log/G29Small67Tail0.accepted"
if [[ "$m" == G29Small67AXIRow1Full1422 ]]; then sha256sum -c --quiet "$D/log/G29Small67PhysicalRow1Full1422.accepted"; fi
export PATH="$B/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
cd "$B/h3-restored-v4"
export LEAN_PATH="$D/obj:$P/obj:$S/obj:$(lake env printenv LEAN_PATH)"
(
flock -w 120 9
awk '/^MemAvailable:/ {exit $2<4450000?1:0}' /proc/meminfo
python "$S/run_timed.py" "$D/log/$m.strict" timeout 60 lean -j1 -M3350 -DwarningAsError=true -R "$D/src" -o "$D/obj/$m.olean" "$D/src/$m.lean" > "$D/log/$m.strict.log" 2>&1
! grep -Eq 'sorryAx|Lean.ofReduceBool' "$D/log/$m.strict.log" || exit 1
python "$S/run_timed.py" "$D/log/$m.kernel" timeout 60 leanchecker -v "$m" > "$D/log/$m.kernel.log" 2>&1
sha256sum "$D/src/$m.lean" "$D/obj/$m.olean" "$D/log/$m."{strict,kernel}{,.log} > "$D/log/$m.accepted"
) 9<"$B/h3-recovery-tools/lean.lock"
