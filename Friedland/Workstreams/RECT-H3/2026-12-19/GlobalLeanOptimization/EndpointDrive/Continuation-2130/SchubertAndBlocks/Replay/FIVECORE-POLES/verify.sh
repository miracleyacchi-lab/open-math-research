#!/usr/bin/env bash
set -euo pipefail
B=$1; shift; W=$B/h3-fivecore-poles
export LEAN_PATH="$W/obj:$B/h3-g29-rehydrate/obj:$B/h3-third-legacy-exact/obj:$LEAN_PATH"
status=0
for m in "$@"; do
  src="$W/src/$m.lean"; sha=$(sha256sum "$src"|cut -d' ' -f1)
  [[ -s "$W/obj/$m.olean" && "$(cat "$W/logs/$m.accepted" 2>/dev/null)" = "$sha" ]] && continue
  if (
    flock -w 500 9 || exit $?
    [[ -s "$W/obj/$m.olean" && "$(cat "$W/logs/$m.accepted" 2>/dev/null)" = "$sha" ]] && exit 0
    awk '/^MemAvailable:/ {exit $2<4450000?1:0}' /proc/meminfo || exit $?
    python3 "$B/h3-g29-rehydrate/run_timed.py" "$W/logs/$m.strict" timeout 125 lean -j1 -M3350 -DwarningAsError=true -R "$W/src" -o "$W/obj/$m.olean" "$src" > "$W/logs/$m.strict.log" 2>&1 || exit $?
    ! grep -q 'sorryAx\|Lean.ofReduceBool' "$W/logs/$m.strict.log" || exit 1
    python3 "$B/h3-g29-rehydrate/run_timed.py" "$W/logs/$m.kernel" timeout 125 leanchecker -v "$m" > "$W/logs/$m.kernel.log" 2>&1 || exit $?
    printf '%s\n' "$sha" > "$W/logs/$m.accepted"
  ) 9<"$B/h3-recovery-tools/lean.lock"; then
    printf '%s strict+K %s\n' "$m" "$sha"
  else
    printf '%s failed\n' "$m"; status=1
  fi
done
exit "$status"
