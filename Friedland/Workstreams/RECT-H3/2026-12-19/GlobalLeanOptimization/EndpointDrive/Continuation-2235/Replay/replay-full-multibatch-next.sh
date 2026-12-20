#!/usr/bin/env bash
set -euo pipefail
B=$1; shift; A=$B/h3-shared-spine-arithmetic; T=$B/h3-g29-rehydrate/run_timed.py
export LEAN_PATH="$A/obj:$LEAN_PATH"
for m in "$@"; do
  s="$A/$m.lean"
  sha=$(sha256sum "$s" | cut -d ' ' -f 1)
  (
    flock -w 500 9
    [[ -s "$A/obj/$m.olean" && "$(cat "$A/log/$m.accepted" 2>/dev/null || true)" = "$sha" ]] && exit 0
    awk '/^MemAvailable:/ {exit $2<4450000?1:0}' /proc/meminfo
    python3 "$T" "$A/log/$m.strict" timeout 75 lean -j1 -M3350 -DwarningAsError=true -R "$A" -o "$A/obj/$m.olean" "$s" > "$A/log/$m.strict.log" 2>&1
    ! grep -Eq "sorryAx|Lean.ofReduceBool" "$A/log/$m.strict.log"
    test "$sha" = "$(sha256sum "$s" | cut -d ' ' -f 1)"
    python3 "$T" "$A/log/$m.kernel" timeout 75 leanchecker -v "$m" > "$A/log/$m.kernel.log" 2>&1
    printf '%s\n' "$sha" > "$A/log/$m.accepted"
  ) 9<"$B/h3-recovery-tools/lean.lock"
done
