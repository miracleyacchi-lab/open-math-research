#!/usr/bin/env bash
set -euo pipefail
D=$(cd "$(dirname "$0")" && pwd); B=$(dirname "$D")
# Hash but never acquire a guard merely to skip a fully sealed group.
unverified=0
for m in "$@"; do
  if [[ -f "$D/$m.accepted" ]]; then
    (cd "$D"; sha256sum -c --quiet "$m.accepted")
  else
    unverified=1
  fi
done
[[ "$unverified" == 1 ]] || exit 0
cd "$B/h3-restored-v4"
export PATH="$B/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
queued=$(date +%s.%N)
guard_log="$D/group-$1-$queued.guard.tsv"
for m in "$@"; do printf "%s\n" "$queued" > "$D/$m.queue-marker"; done
(
  flock -w 180 9 || { echo LOCK_TIMEOUT; exit 75; }
  [[ "$(TZ=Asia/Tokyo date +%H:%M:%S)" < "01:27:00" ]] || { echo CHECKPOINT_GATE; exit 75; }
  awk '/^MemAvailable:/ {exit $2<4450000?1:0}' /proc/meminfo || { echo MEMORY_GATE; exit 75; }
  printf 'queued\t%s\nacquired\t%s\n' "$queued" "$(date +%s.%N)" >"$guard_log"
  trap 'printf "released\t%s\n" "$(date +%s.%N)" >>"$guard_log"' EXIT
  for m in "$@"; do
    p=; label=R1
    if [[ -f "$D/$m.accepted" ]]; then (cd "$D"; sha256sum -c --quiet "$m.accepted"); continue; fi
    [[ "$(TZ=Asia/Tokyo date +%H:%M:%S)" < "01:27:00" ]] || { echo CHECKPOINT_GATE; exit 75; }
    export LEAN_PATH=$(cat "$D/STRICT$p-LEAN-PATH")
    python3 "$B/h3-g9-third-exact/run-process-metrics.py" timeout 22 lean -j1 -M3350 -DwarningAsError=true -R "$D" -o "$D/$m.olean" "$D/$m.lean" >"$D/$m.$label.strict.log" 2>&1 || { cat "$D/$m.$label.strict.log"; exit 1; }
    cat "$D/$m.$label.strict.log"
    export LEAN_PATH=$(cat "$D/K$p-LEAN-PATH")
    python3 "$B/h3-g9-third-exact/run-process-metrics.py" timeout 17 leanchecker -v "$m" >"$D/$m.$label.kernel.log" 2>&1 || { cat "$D/$m.$label.kernel.log"; exit 1; }
    cat "$D/$m.$label.kernel.log"
    (cd "$D"; sha256sum "$m.lean" "$m.olean" "$m.$label.strict.log" "$m.$label.kernel.log") >"$D/$m.accepted"
  done
) 9<"$B/h3-recovery-tools/lean.lock"
