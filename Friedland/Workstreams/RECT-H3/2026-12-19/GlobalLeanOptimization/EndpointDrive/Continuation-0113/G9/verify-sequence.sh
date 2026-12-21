#!/usr/bin/env bash
set -euo pipefail
B=$(realpath "$1"); D=$(cd "$(dirname "$0")" && pwd)
W=$B/h3-g9-third-exact; shift
export PATH="$B/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
prev=${G9_VARIATION_DIR:-/tmp/h3-g9-g2-variation-1139-Zcg2rm}
rad=${G9_RADICAL_DIR:-/tmp/h3-g9-receipt-1159-shLkC7/Verified}
(cd "$rad"; sha256sum -c --quiet "$D/OBJECT-PINS")
export LEAN_PATH="$D:$B/h3-publish-0027/G9:$B/h3-publish-0005/G9:$B/h3-publish-2342/G9:$B/h3-publish-2320/G9:$B/h3-publish-2258/G9:$B/h3-publish-2232/G9:$B/h3-publish-2123/G9:$B/h3-publish-2018/G9:$B/h3-publish-1920/G9:$B/h3-publish-1854/G9:$B/h3-publish-1828/G9:$B/h3-publish-1759/G9:$B/h3-publish-1732/G9:$B/h3-publish-1703/G9:$B/h3-publish-1624/G9:$B/h3-publish-1353/G9:$B/h3-publish-1552/G9:$B/h3-publish-1522/G9:$B/h3-publish-1445/G9:$B/h3-publish-1331/G9:$B/h3-publish-1422/G9:$B/h3-publish-1312/G9:$B/h3-publish-1312/G9:$B/h3-publish-1226/G9:$rad:$prev:/tmp/h3-g9-literal-transport-1104-P43eN4:$W/obj:$B/h3-third-legacy-exact/obj:$B/h3-band-rehydrate/obj"
printf '%s  %s\n' 3dd3effc277826c71913ebc04beca886c49bee2322196abbb3279bbad29cc38f "$prev/ThirdG9G2FourVariation1139.olean" | sha256sum -c --strict | tee "$D/ACTIVE-IMPORT-PIN"
(cd "$B/h3-restored-v4"; sha256sum -c --quiet "$D/TOOLCHAIN-PINS")
(cd "$B"; sha256sum -c --quiet "$D/UPSTREAM-PINS")
(cd "$B"; sha256sum -c --quiet "$D/1920-PINS")
(cd "$B"; sha256sum -c --quiet "$D/2018-PINS")
(cd "$B"; sha256sum -c --quiet "$D/2123-PINS")
(cd "$B"; sha256sum -c --quiet "$D/2232-PINS")
(cd "$B"; sha256sum -c --quiet "$D/2258-PINS")
(cd "$B"; sha256sum -c --quiet "$D/2320-PINS")
sha256sum -c --quiet "$D/WEIGHTED-TRANSPORT-PIN"
(cd "$B"; sha256sum -c --quiet "$D/2342-PINS")
(cd "$B"; sha256sum -c --quiet "$D/0005-PINS")
(cd "$B"; sha256sum -c --quiet "$D/0027-PINS")
exec 9<"$B/h3-recovery-tools/lean.lock"
start=$(date +%s)
flock -w "${G9_WAIT_SECONDS:-90}" -x 9 || exit 75
acquired=$(date +%s)
for m in "$@"; do
  if [[ -s "$D/$m.accepted" ]]; then
    (cd "$D"; sha256sum -c --quiet "$m.accepted"); continue
  fi
  mem=$(awk '/^MemAvailable:/ {print $2;exit}' /proc/meminfo); [[ "$mem" -ge 4450000 ]] || exit 75
  printf '%s strict leaseWaitSeconds=%s heldSecondsBefore=%s MemAvailableKiB=%s\n' "$m" "$(( acquired-start ))" "$(( $(date +%s)-acquired ))" "$mem" >"$D/$m.strict.guard"
  if [[ ! -s "$D/$m.strict-ok" ]]; then
    (cd "$B/h3-restored-v4"; python3 "$W/run-process-metrics.py" timeout 22 lake env bash -c 'cd "$1"; exec lean -j1 -M3350 -DwarningAsError=true -o "$2.olean" "$2.lean"' invoke "$D" "$m") >"$D/$m.strict.log" 2>&1 || { rc=$?; cat "$D/$m.strict.log"; exit "$rc"; }
    grep -Fq '"exit": 0' "$D/$m.strict.log"
    if grep -E "sorryAx|Lean.ofReduceBool|native_decide" "$D/$m.strict.log"; then exit 1; fi
    (cd "$D"; sha256sum "$m.lean" "$m.olean" "$m.strict.log" >"$m.strict-ok")
  else
    (cd "$D"; sha256sum -c --quiet "$m.strict-ok")
  fi
  mem=$(awk '/^MemAvailable:/ {print $2;exit}' /proc/meminfo); [[ "$mem" -ge 4450000 ]] || exit 75
  printf '%s kernel leaseWaitSeconds=%s heldSecondsBefore=%s MemAvailableKiB=%s\n' "$m" "$(( acquired-start ))" "$(( $(date +%s)-acquired ))" "$mem" >"$D/$m.kernel.guard"
  (cd "$B/h3-restored-v4"; python3 "$W/run-process-metrics.py" timeout 17 lake env bash -c 'cd "$1"; exec leanchecker -v "$2"' invoke "$D" "$m") >"$D/$m.kernel.log" 2>&1 || { rc=$?; cat "$D/$m.kernel.log"; exit "$rc"; }
  grep -Fq '"exit": 0' "$D/$m.kernel.log"
  if grep -E "sorryAx|Lean.ofReduceBool|native_decide" "$D/$m.kernel.log"; then exit 1; fi
  (cd "$D"; sha256sum "$m.lean" "$m.olean" "$m.strict.log" "$m.kernel.log" "$m.strict.guard" "$m.kernel.guard" >"$m.accepted")
  cat "$D/$m.strict.log" "$D/$m.kernel.log" "$D/$m.accepted"
done
