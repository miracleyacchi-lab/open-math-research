#!/bin/bash
set -euo pipefail
B=$PWD; D="$B/h3-publish-1353/G29Physical"
sha256sum -c --quiet "$D/INPUT-SHA256"
export PATH="$B/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
S="$B/h3-g29-rehydrate"
cd "$B/h3-restored-v4"
export LEAN_PATH="$D/obj:$S/obj:$(lake env printenv LEAN_PATH)"
for path in "$D/src/"*.lean; do :; done
while read -r mode m _; do
  [[ "$mode" == SRC && "$m" != ProjectedLift ]] || continue
  [[ ! -f "$D/log/$m.accepted" ]] || { sha256sum -c --quiet "$D/log/$m.accepted"; continue; }
  (
  flock -w 420 9
  awk '/^MemAvailable:/ {exit $2<4450000?1:0}' /proc/meminfo
  echo "$m strict start"
  python "$S/run_timed.py" "$D/log/$m.strict" timeout 130 lean -j1 -M3350 -DwarningAsError=true -R "$D/src" -o "$D/obj/$m.olean" "$D/src/$m.lean" > "$D/log/$m.strict.log" 2>&1
  ! grep -Eq 'sorryAx|Lean.ofReduceBool' "$D/log/$m.strict.log" || exit 1
  python "$S/run_timed.py" "$D/log/$m.kernel" timeout 130 leanchecker -v "$m" > "$D/log/$m.kernel.log" 2>&1
  sha256sum "$D/src/$m.lean" "$D/obj/$m.olean" "$D/log/$m."{strict,kernel}{,.log} > "$D/log/$m.accepted"
  echo "$m strict/K accepted"
  ) 9<"$B/h3-recovery-tools/lean.lock"
done < "$D/MISSING-ORDER.tsv"
