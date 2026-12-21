#!/usr/bin/env bash
set -euo pipefail
D=$(cd "$(dirname "$0")" && pwd); B=$(dirname "$D")
cd "$B/h3-restored-v4"
export PATH="$B/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
queued=$(date +%s.%N)
(
  flock -w 180 9 || { echo LOCK_TIMEOUT; exit 75; }
  [[ "$(TZ=Asia/Tokyo date +%H:%M:%S)" < "21:34:31" ]] || { echo CHECKPOINT_GATE; exit 75; }
  awk '/^MemAvailable:/ {exit $2<4450000?1:0}' /proc/meminfo || { echo MEMORY_GATE; exit 75; }
  printf 'queued\t%s\nacquired\t%s\n' "$queued" "$(date +%s.%N)" >"$D/group.guard.tsv"
  trap 'printf "released\t%s\n" "$(date +%s.%N)" >>"$D/group.guard.tsv"' EXIT
  for m in "$@"; do
    p=; label=R1
    [[ "$m" != HigherStaticOppInteger2123 ]] || label=R3
    [[ "$m" != LatestP21IntegerResidual2123 ]] || { p=-P21; label=R2; }
    if [[ -f "$D/$m.accepted" ]]; then (cd "$D"; sha256sum -c --quiet "$m.accepted"); continue; fi
    export LEAN_PATH=$(cat "$D/STRICT$p-LEAN-PATH")
    python3 "$B/h3-g9-third-exact/run-process-metrics.py" timeout 22 lean -j1 -M3350 -DwarningAsError=true -R "$D" -o "$D/$m.olean" "$D/$m.lean" >"$D/$m.$label.strict.log" 2>&1 || { cat "$D/$m.$label.strict.log"; exit 1; }
    cat "$D/$m.$label.strict.log"
    export LEAN_PATH=$(cat "$D/K$p-LEAN-PATH")
    python3 "$B/h3-g9-third-exact/run-process-metrics.py" timeout 17 leanchecker -v "$m" >"$D/$m.$label.kernel.log" 2>&1 || { cat "$D/$m.$label.kernel.log"; exit 1; }
    cat "$D/$m.$label.kernel.log"
    (cd "$D"; sha256sum "$m.lean" "$m.olean" "$m.$label.strict.log" "$m.$label.kernel.log") >"$D/$m.accepted"
  done
) 9<"$B/h3-recovery-tools/lean.lock"
