#!/usr/bin/env bash
set -euo pipefail
# Usage: bash regenerate.sh ABSOLUTE_RESTORED_WORKSPACE_ROOT [ABSOLUTE_OUTPUT_DIR]
# Copies only the two new modules into a fresh output directory.
B=$(realpath "${1:?restored workspace root required}")
S=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
if [[ $# -ge 2 ]]; then
  D=$2; mkdir -- "$D"; D=$(realpath "$D")
else
  D=$(mktemp -d /tmp/h3-third-wing-a17-first-replay-XXXXXX)
fi
printf 'artifacts=%s\n' "$D"
W=$B/h3-g9-third-exact; T=$B/h3-third-legacy-exact; R=$B/h3-durable-restart
export PATH="$B/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
export LEAN_PATH="${CENTERED_WIDTH_OBJECTS:-/tmp/centered-width-recovery/obj}:$B/h3-centered-next25/obj:$B/h3-centered-next42/obj:$B/h3-centered-next74/obj:$W/obj:$B/h3-sixone-eta-overlay/obj:$T/wide-analytic-obj:$T/archive-binary-obj:$T/obj:$B/h3-third-geometry-rehydrate/obj:$R/obj:$B/h3-recovery-publish/ThirdGap:$B/h3-g29-rehydrate/obj:$B/h3-band-rehydrate/obj:${LEAN_PATH:-}"
export LEAN_PATH="$D:$LEAN_PATH"
cd "$B"
sha256sum -c "$S/INPUT_SHA256SUMS"
lean --version | grep -F 'commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
cp -- "$S"/ThirdWingThinA17Part00.lean "$S"/OfficialAfterThirdWingA17First0910.lean "$D/"
for m in ThirdWingThinA17Part00 OfficialAfterThirdWingA17First0910; do
  (
    exec 9<"$B/h3-recovery-tools/lean.lock"
    flock -x 9
    while [ "$(awk '/MemAvailable/{print $2}' /proc/meminfo)" -lt 4450000 ]; do sleep 5; done
    cd "$B/h3-restored-v4"
    python3 "$W/run-process-metrics.py" timeout 170 lake env bash -c 'cd "$1"; exec lean -j1 -M3350 -DwarningAsError=true -o "$2.olean" "$2.lean"' invoke "$D" "$m" >"$D/$m.strict.log" 2>&1
    python3 "$W/run-process-metrics.py" timeout 170 lake env bash -c 'cd "$1"; exec leanchecker -v "$2"' invoke "$D" "$m" >"$D/$m.kernel.log" 2>&1
  )
  cat "$D/$m.strict.log" "$D/$m.kernel.log"
done
cd "$D"
sha256sum -- *.lean *.olean *.strict.log *.kernel.log > SHA256SUMS
cat SHA256SUMS
