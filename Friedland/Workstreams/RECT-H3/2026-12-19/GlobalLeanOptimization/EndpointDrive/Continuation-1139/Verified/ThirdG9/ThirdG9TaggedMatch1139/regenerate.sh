#!/usr/bin/env bash
set -euo pipefail
B=$(realpath "$1"); D=$(cd "$(dirname "$0")" && pwd)
W=$B/h3-g9-third-exact; m=ThirdG9TaggedMatch1139
export PATH="$B/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
prev=/tmp/h3-g9-literal-transport-1104-P43eN4
export LEAN_PATH="$D:$prev:$W/obj:$B/h3-third-legacy-exact/obj:$B/h3-band-rehydrate/obj"
printf '%s  %s\n' 1e788626e180405ced2fbbd7c60f4326cb1268c608f148852b124b2a49dfebdd "$prev/ThirdG9LiteralStarMatrix1104.olean" | sha256sum -c --strict | tee "$D/ACTIVE-IMPORT-PIN"
(cd "$B/h3-restored-v4"; sha256sum -c --quiet "$D/TOOLCHAIN-PINS")
if [[ -s "$D/$m.accepted" ]]; then (cd "$D"; sha256sum -c --quiet "$m.accepted"); exit 0; fi
lease() (
  kind=$1; exec 9<"$B/h3-recovery-tools/lean.lock"; start=$(date +%s)
  flock -w "${G9_WAIT_SECONDS:-12}" -x 9 || exit 75
  mem=$(awk '/^MemAvailable:/ {print $2;exit}' /proc/meminfo); [[ "$mem" -ge 4450000 ]] || exit 75
  printf '%s %s guardWaitSeconds=%s MemAvailableKiB=%s\n' "$m" "$kind" "$(( $(date +%s)-start ))" "$mem" >"$D/$m.$kind.guard"
  cd "$B/h3-restored-v4"
  if [[ "$kind" = strict ]]; then
    python3 "$W/run-process-metrics.py" timeout 45 lake env bash -c 'cd "$1"; exec lean -j1 -M3350 -DwarningAsError=true -o "$2.olean" "$2.lean"' invoke "$D" "$m" >"$D/$m.strict.log" 2>&1
  else
    python3 "$W/run-process-metrics.py" timeout 45 lake env bash -c 'cd "$1"; exec leanchecker -v "$2"' invoke "$D" "$m" >"$D/$m.kernel.log" 2>&1
  fi
)
if [[ ! -s "$D/$m.strict-ok" ]]; then
 lease strict || { rc=$?; if [[ "$rc" != 75 ]]; then cat "$D/$m.strict.log"; fi; exit "$rc"; }
 grep -Fq '"exit": 0' "$D/$m.strict.log"
 if grep -E "sorryAx|Lean.ofReduceBool|native_decide" "$D/$m.strict.log"; then exit 1; fi
 (cd "$D"; sha256sum "$m.lean" "$m.olean" "$m.strict.log" >"$m.strict-ok")
 cat "$D/$m.strict.guard" "$D/$m.strict.log"
fi
(cd "$D"; sha256sum -c --quiet "$m.strict-ok")
lease kernel || { rc=$?; if [[ "$rc" != 75 ]]; then cat "$D/$m.kernel.log"; fi; exit "$rc"; }
grep -Fq '"exit": 0' "$D/$m.kernel.log"
if grep -E "sorryAx|Lean.ofReduceBool|native_decide" "$D/$m.kernel.log"; then exit 1; fi
(cd "$D"; sha256sum "$m.lean" "$m.olean" "$m.strict.log" "$m.kernel.log" "$m.strict.guard" "$m.kernel.guard" >"$m.accepted")
cat "$D/$m.kernel.guard" "$D/$m.kernel.log" "$D/$m.accepted"
