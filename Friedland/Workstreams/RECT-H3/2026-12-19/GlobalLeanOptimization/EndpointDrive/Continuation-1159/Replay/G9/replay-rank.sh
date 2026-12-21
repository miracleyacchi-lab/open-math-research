#!/usr/bin/env bash
set -euo pipefail
B=$(realpath "$1"); S=$(cd "$(dirname "$0")" && pwd); D=${G9_SOURCE_DIR:-$(cd "$(dirname "$0")/../Verified" && pwd)}
W=$B/h3-g9-third-exact; m=ThirdG9G2RightRadicalRank1159
export PATH="$B/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
prev=${G9_VARIATION_DIR:-/tmp/h3-g9-g2-variation-1139-Zcg2rm}
export LEAN_PATH="$D:$prev:$W/obj"
printf '%s  %s\n' 3dd3effc277826c71913ebc04beca886c49bee2322196abbb3279bbad29cc38f "$prev/ThirdG9G2FourVariation1139.olean" | sha256sum -c --strict | cat
(cd "$B/h3-restored-v4"; sha256sum -c --quiet "$S/TOOLCHAIN-PINS")
if [[ "$m" = ThirdG9G2RightRadicalRank1159 ]]; then (cd "$D"; sha256sum -c --quiet ThirdG9G2RightRadical1159.accepted); fi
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
