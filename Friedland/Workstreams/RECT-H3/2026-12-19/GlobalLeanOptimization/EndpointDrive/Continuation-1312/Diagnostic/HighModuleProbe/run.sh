#!/bin/bash
set -euo pipefail
W=$(pwd); D="$W/h3-publish-1312/Diagnostic/HighModuleProbe"
export PATH="$W/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
cd "$W/h3-restored-v4"
export LEAN_PATH="$D/obj:$(lake env printenv LEAN_PATH)"
printf '%s\n' "$LEAN_PATH" > "$D/log/LEAN_PATH"
lean --version > "$D/log/VERSION"
for m in "$@"; do
 (
   exec 9<"$W/h3-recovery-tools/lean.lock"; s=$(date +%s%N)
   flock -w 300 9; got=$(date +%s%N)
   awk '/^MemAvailable:/ {exit $2<4450000?1:0}' /proc/meminfo
   set +e
   python3 "$W/h3-g29-rehydrate/run_timed.py" "$D/log/$m.strict" timeout 45 lean -j1 -M3350 -DwarningAsError=true -R "$D/src" -o "$D/obj/$m.olean" "$D/src/$m.lean" >"$D/log/$m.strict.log" 2>&1
   ec=$?; set -e
   if [ "$ec" = 0 ]; then
     awk '/^MemAvailable:/ {exit $2<4450000?1:0}' /proc/meminfo
     python3 "$W/h3-g29-rehydrate/run_timed.py" "$D/log/$m.kernel" timeout 45 leanchecker -v "$m" >"$D/log/$m.kernel.log" 2>&1 || { cat "$D/log/$m.kernel.log"; exit 1; }
   fi
   echo "$m strict_exit=$ec wait_ms=$(((got-s)/1000000)) held_ms=$((($(date +%s%N)-got)/1000000))"
   cat "$D/log/$m.strict.log"
 )
done
