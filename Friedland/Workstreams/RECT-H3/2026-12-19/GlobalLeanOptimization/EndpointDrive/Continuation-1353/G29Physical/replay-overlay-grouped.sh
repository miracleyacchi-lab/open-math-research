#!/bin/bash
set -euo pipefail
B=$PWD; D="$B/h3-publish-1353/G29Physical"; A="$D/allowed-overlay"; S="$B/h3-g29-rehydrate"
(cd "$A"; sha256sum -c --quiet SHA256SUMS)
export PATH="$B/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
cd "$B/h3-restored-v4"
export LEAN_PATH="$D/obj:$S/obj:$(lake env printenv LEAN_PATH)"
units=("$@"); i=0
while ((i<${#units[@]}));do
 exec 9<"$B/h3-recovery-tools/lean.lock"
 ts=$(date +%s%N)
 flock -w 180 9
 start=$(date +%s%N)
 echo "guard_wait_ms=$(( (start-ts)/1000000 )) next=${units[i]}"
 group=0
 while ((i<${#units[@]} && group<4 && $(date +%s%N)-start<22000000000));do
  m=${units[i]}
  if [[ -f "$D/log/$m.accepted" ]]; then sha256sum -c --quiet "$D/log/$m.accepted"; ((i+=1)); continue;fi
  (
  awk '/^MemAvailable:/ {exit $2<4450000?1:0}' /proc/meminfo
  echo "$m overlay strict start"
  python "$S/run_timed.py" "$D/log/$m.overlay.strict" timeout 130 lean -j1 -M3350 -DwarningAsError=true -R "$A" -o "$D/obj/$m.olean" "$A/$m.lean" > "$D/log/$m.overlay.strict.log" 2>&1
  ! grep -Eq 'sorryAx|Lean.ofReduceBool' "$D/log/$m.overlay.strict.log" || exit 1
  awk '/^MemAvailable:/ {exit $2<4450000?1:0}' /proc/meminfo
  python "$S/run_timed.py" "$D/log/$m.overlay.kernel" timeout 130 leanchecker -v "$m" > "$D/log/$m.overlay.kernel.log" 2>&1
  sha256sum "$A/$m.lean" "$D/obj/$m.olean" "$D/log/$m.overlay."{strict,kernel}{,.log} > "$D/log/$m.accepted"
  echo "$m overlay strict/K accepted"
)
  ((i+=1)); ((group+=1))
 done
 echo "guard_hold_ms=$(( ($(date +%s%N)-start)/1000000 ))"
 exec 9<&-
done
