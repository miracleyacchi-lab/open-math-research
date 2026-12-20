#!/usr/bin/env bash
set -euo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd)
s=$root/h3-g29-rehydrate
tools=$root/h3-recovery-tools
export PATH="$tools/lean-4.33.1-linux/bin:$PATH"
exec 7>"$s/left32-continuation.lock"
flock -n 7 || { echo 'existing G29 worker; no duplicate'; exit 0; }
cd "$root/h3-restored-v4"
export LEAN_PATH="$s/obj:$(lake env printenv LEAN_PATH)"
run() {
  local m=$1 source_root=$2 mode=$3
  local src="$source_root/$m.lean" sha strict=0
  [[ "$m" != G29Small01Words0Receipt0 && ! "$m" =~ ^G29Small01Words0Receipt[0-9] ]] || return 90
  if [[ "$mode" == restore-only && -s "$s/obj/$m.olean" ]]; then return 0; fi
  sha=$(sha256sum "$src") || return 3
  sha=${sha%% *}
  if [[ -s "$s/obj/$m.olean" && "$(cat "$s/log/$m.accepted" 2>/dev/null || true)" == "$sha $mode" ]]; then return 0; fi
  (
    while true; do
      exec 9>"$tools/lean.lock"
      if flock -w 360 9 && awk '/^MemAvailable:/ {exit $2<4450000?1:0}' /proc/meminfo; then break; fi
      exec 9>&-; sleep 12
    done
    python "$s/run_timed.py" "$s/log/$m.strict" timeout 130 lean -j1 -M3350 -DwarningAsError=true \
       -R "$source_root" -o "$s/obj/$m.olean" "$src" > "$s/log/$m.log" 2>&1 || strict=$?
    if [[ "$strict" != 0 ]] || grep -Eq 'sorryAx|Lean.ofReduceBool' "$s/log/$m.log"; then
      rm -f "$s/obj/$m.olean"; echo "$m failed"; cat "$s/log/$m.log"; exit 1
    fi
    if [[ "$mode" == strict-independent ]]; then
      python "$s/run_timed.py" "$s/log/$m.kernel" timeout 130 leanchecker -v "$m" > "$s/log/$m.kernel.log" 2>&1 || { cat "$s/log/$m.kernel.log"; exit 1; }
    fi
    printf '%s %s\n' "$sha" "$mode" > "$s/log/$m.accepted"
    echo "$m $mode $sha"
    if [[ "$mode" == strict-independent ]]; then
      target="$root/h3-recovery-publish/G29/NewConsumers/$m"
      mkdir -p "$target"
      cp -n "$src" "$s/log/$m".{accepted,strict,kernel,log,kernel.log} "$s/obj/$m.olean" "$target/"
      cd "$target"
      sha256sum "$m".{lean,accepted,strict,kernel,log,kernel.log,olean} > SHA256SUMS
      sha256sum -c --status SHA256SUMS
    fi
  )
}
source_root="$s/left32"
(cd "$source_root"; sha256sum -c PINNED_ARCHIVE_SHA256)
for m in G29Temporal32At8_01LData G29Temporal32At8_01LRows0 G29Temporal32At8_01LRows64 G29Temporal32At8_01LRows128 G29Temporal32At8_01LRows192 G29Temporal32At8_01LRows256 G29Temporal32At8_01LRows320 G29Temporal32At8_01LRows384 G29Temporal32At8_01LRows448 G29Temporal32At8_01LRows512 G29Temporal32At8_01LRows576 G29Temporal32At8_01LRows640 G29Temporal32At8_01LRows704 G29Temporal32At8_01LRows768 G29Temporal32At8_01LRows832 G29Temporal32At8_01LRows896 G29Temporal32At8_01LRows960 G29Temporal32At8_01LRows1024 G29Temporal32At8_01L; do
  run "$m" "$source_root/row-split" restore-only
done
run G29Temporal01LBoundary40 "$source_root" restore-only
run G29Temporal01LActual32At8Core "$source_root" strict-independent
run G29Temporal01LActual40Joined "$source_root" strict-independent
