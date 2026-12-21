#!/usr/bin/env bash
set -euo pipefail
B=$(realpath "${1:?workspace root}"); D=$(cd "$(dirname "$0")" && pwd)
W=$B/h3-g9-third-exact; T=$B/h3-third-legacy-exact
m=ThirdG9LiteralStarMatrix1104
export PATH="$B/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
export LEAN_PATH="$D:$W/obj:$T/obj:$B/h3-band-rehydrate/obj:${LEAN_PATH:-}"
cat <<PINS | sha256sum -c --strict
57ebc2a4e493c474c5b8cf5b2c77c46c724c9e5afb45571c9732d5afea654f6a  $W/obj/ThirdG9PhysicalGridTransport.olean
fa2ef00ea68268c95f2366ef468510e5bd49ebf71b074645307241137d962a20  $B/h3-band-rehydrate/obj/ProjectedTangent.olean
8fff6d48ccdb6a4b70850a2a76ad7b73a63947f59299464537d200a32dc8ca64  $T/obj/ContactOpen.olean
PINS
if [[ -s "$D/$m.accepted" ]]; then (cd "$D"; sha256sum -c --quiet "$m.accepted"); exit 0; fi
lease() (
  kind=$1; exec 9<"$B/h3-recovery-tools/lean.lock"; start=$(date +%s)
  if [[ -n ${G9_WAIT_SECONDS:-} ]]; then flock -w "$G9_WAIT_SECONDS" -x 9 || exit 75;
  else flock -n -x 9 || exit 75; fi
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
 lease strict || { rc=$?; test ! -s "$D/$m.strict.log" || cat "$D/$m.strict.log"; exit "$rc"; }
 grep -Fq '"exit": 0' "$D/$m.strict.log"
 if grep -E 'sorryAx|Lean.ofReduceBool|native_decide' "$D/$m.strict.log"; then exit 1; fi
 (cd "$D"; sha256sum "$m.lean" "$m.olean" "$m.strict.log" > "$m.strict-ok")
 cat "$D/$m.strict.guard" "$D/$m.strict.log"
fi
(cd "$D"; sha256sum -c --quiet "$m.strict-ok")
lease kernel || { rc=$?; test ! -s "$D/$m.kernel.log" || cat "$D/$m.kernel.log"; exit "$rc"; }
grep -Fq '"exit": 0' "$D/$m.kernel.log"
if grep -E 'sorryAx|Lean.ofReduceBool|native_decide' "$D/$m.kernel.log"; then exit 1; fi
(cd "$D"; sha256sum "$m.lean" "$m.olean" "$m.strict.log" "$m.kernel.log" "$m.strict.guard" "$m.kernel.guard" > "$m.accepted")
cat "$D/$m.kernel.guard" "$D/$m.kernel.log" "$D/$m.accepted"
