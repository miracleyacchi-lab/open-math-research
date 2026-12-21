#!/usr/bin/env bash
set -euo pipefail
S=$(cd "$(dirname "$0")" && pwd); B=$(cd "$S/../.." && pwd)
m=${1:?module}
C=$(date -u -d '2026-12-21 12:36:00' +%s)
if [[ -s "$S/log/$m.accepted" ]]; then cd "$S"; sha256sum -c --quiet "log/$m.accepted"; exit; fi
(( $(date +%s) < C )) || exit 4
export PATH="$B/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
STRICT_PATH="$S/obj:$B/h3-publish-2018/Endpoints/obj:$B/h3-general-2018:$(cat "$B/h3-publish-1920/ResidualScope/SELECTED-LEAN-PATH")"
KERNEL_PATH="$S/obj:$B/h3-publish-2018/Endpoints/obj:$B/h3-general-2018:$B/h3-publish-1920/Endpoints/Verified:$(cat "$B/h3-publish-1920/ResidualScope/KERNEL-LEAN-PATH-REGULAR"):$(cat "$B/h3-higher-cumulative-1920/canonical/KERNEL-LEAN-PATH-REGULAR")"
if [[ "$m" == OfficialA17Next62018 ]]; then
  STRICT_PATH="$S/obj:$B/h3-publish-2018/LatestFixed/obj:$B/h3-publish-2018/Endpoints/obj:$(cat "$B/h3-publish-2018/General/Replay/STRICT-LIVE-LEAN-PATH")"
  KERNEL_PATH="$S/obj:$B/h3-publish-2018/LatestFixed/obj:$B/h3-publish-2018/Endpoints/obj:$(cat "$B/h3-publish-2018/General/Replay/K-LIVE-LEAN-PATH")"
fi
export S B C STRICT_PATH KERNEL_PATH
cd "$B/h3-restored-v4"
T=$(date +%s.%N); export T
flock -E 75 -w 135 "$B/h3-recovery-tools/lean.lock" timeout 41 bash -c '
  set -euo pipefail
  m="$1"
  G="$S/log/$m.$T.guard.tsv"
  printf "queued\t%s\nacquired\t%s\n" "$T" "$(date +%s.%N)" > "$G"
  trap '"'"'printf "released\t%s\n" "$(date +%s.%N)" >> "$G"'"'"' EXIT
  (( $(date +%s) < C )) || exit 4
  awk '"'"'/^MemAvailable:/ {found=1; if($2<4450000)bad=1} END{exit !found||bad}'"'"' /proc/meminfo
  export LEAN_PATH="$STRICT_PATH"
  python3 "$B/h3-g9-third-exact/run-process-metrics.py" timeout 22 lean -j1 -M3350 -DwarningAsError=true -R "$S/Source" -o "$S/obj/$m.olean" "$S/Source/$m.lean" >"$S/log/$m.strict" 2>&1
  grep -E "sorryAx|Lean.ofReduceBool|native_decide|exit.: [1-9]" "$S/log/$m.strict" && exit 1
  export LEAN_PATH="$KERNEL_PATH"
  python3 "$B/h3-g9-third-exact/run-process-metrics.py" timeout 17 leanchecker -v "$m" >"$S/log/$m.kernel" 2>&1
  grep -E "sorryAx|Lean.ofReduceBool|native_decide|exit.: [1-9]" "$S/log/$m.kernel" && exit 1
  cd "$S"
  sha256sum "Source/$m.lean" "obj/$m.olean" "log/$m.strict" "log/$m.kernel" > "log/$m.accepted"
  cat "log/$m.strict" "log/$m.kernel"
' _ "$m"
