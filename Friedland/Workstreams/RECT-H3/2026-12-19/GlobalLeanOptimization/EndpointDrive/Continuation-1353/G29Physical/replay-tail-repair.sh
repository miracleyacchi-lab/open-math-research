#!/bin/bash
set -euo pipefail
B=$PWD; D="$B/h3-publish-1353/G29Physical"; A="$D/tail-overlay"; S="$B/h3-g29-rehydrate"
(cd "$A"; sha256sum -c --quiet SHA256SUMS)
export PATH="$B/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
cd "$B/h3-restored-v4"
export LEAN_PATH="$D/obj:$S/obj:$(lake env printenv LEAN_PATH)"
for m in "$@";do (
  flock -w 420 9
  awk '/^MemAvailable:/ {exit $2<4450000?1:0}' /proc/meminfo
  echo "$m overlay strict start"
  python "$S/run_timed.py" "$D/log/$m.pinnedRepair.strict" timeout 130 lean -j1 -M3350 -DwarningAsError=true -R "$A" -o "$D/obj/$m.olean" "$A/$m.lean" > "$D/log/$m.pinnedRepair.strict.log" 2>&1
  ! grep -Eq 'sorryAx|Lean.ofReduceBool' "$D/log/$m.pinnedRepair.strict.log" || exit 1
  python "$S/run_timed.py" "$D/log/$m.pinnedRepair.kernel" timeout 130 leanchecker -v "$m" > "$D/log/$m.pinnedRepair.kernel.log" 2>&1
  sha256sum "$A/$m.lean" "$D/obj/$m.olean" "$D/log/$m.pinnedRepair."{strict,kernel}{,.log} > "$D/log/$m.accepted"
  echo "$m overlay strict/K accepted"
) 9<"$B/h3-recovery-tools/lean.lock";done
