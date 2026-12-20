#!/usr/bin/env bash
set -euo pipefail
r=$(cd "$(dirname "$0")/.." && pwd)
s=$r/h3-upper47-marked42-audit
export PATH="$r/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
cd "$r/h3-restored-v4"
export LEAN_PATH="$s/obj:$r/h3-g29-rehydrate/obj:$(lake env printenv LEAN_PATH)"
m=Upper47ActualSignatureCoverShards
sha=$(sha256sum "$s/src/$m.lean"|cut -d' ' -f1)
[[ -s "$s/obj/$m.olean" && "$(cat "$s/log/$m.accepted" 2>/dev/null)" == "$sha" ]] && exit 0
exec 9>"$r/h3-recovery-tools/lean.lock"
flock -w "${1:-75}" 9 || { echo 'shared guard busy; no check started'; exit 3; }
awk '/^MemAvailable:/ {exit $2<4450000?1:0}' /proc/meminfo || { echo 'memory guard; no check started'; exit 3; }
python "$r/h3-g29-rehydrate/run_timed.py" "$s/log/$m.strict" timeout 130 lean -j1 -M3350 -DwarningAsError=true -R "$s/src" -o "$s/obj/$m.olean" "$s/src/$m.lean" > "$s/log/$m.log" 2>&1 || { cat "$s/log/$m.log"; exit 1; }
! grep -Eq 'sorryAx|Lean.ofReduceBool' "$s/log/$m.log"
python "$r/h3-g29-rehydrate/run_timed.py" "$s/log/$m.kernel" timeout 130 leanchecker -v "$m" > "$s/log/$m.kernel.log" 2>&1
printf '%s\n' "$sha" > "$s/log/$m.accepted"
cat "$s/log/$m.strict" "$s/log/$m.kernel"
