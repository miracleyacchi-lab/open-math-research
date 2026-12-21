#!/usr/bin/env bash
set -euo pipefail
: "${1:?restored workspace root}" "${2:?first accepted Wing artifact directory}" "${3:?second batch output directory}"
cd -- "$1"; P=$(realpath "$2"); D=$(realpath "$3")
B=$PWD
W=$B/h3-g9-third-exact; T=$B/h3-third-legacy-exact; R=$B/h3-durable-restart
export PATH="$B/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
export LEAN_PATH="/tmp/centered-width-recovery/obj:$B/h3-centered-next25/obj:$B/h3-centered-next42/obj:$B/h3-centered-next74/obj:$W/obj:$B/h3-sixone-eta-overlay/obj:$T/wide-analytic-obj:$T/archive-binary-obj:$T/obj:$B/h3-third-geometry-rehydrate/obj:$R/obj:$B/h3-recovery-publish/ThirdGap:$B/h3-g29-rehydrate/obj:$B/h3-band-rehydrate/obj:${LEAN_PATH:-}"

export LEAN_PATH="$D:$P:$LEAN_PATH"
cat <<INPUTS | sha256sum -c --strict
74fae6c06b520681140ea13883ce958d657db5aa03e437b0c4d49a0fe1c21cf9  $P/OfficialAfterThirdWingA17First0910.olean
5debf36afc9c17d15ded2ef761595be142462bbf4ed97bdc3b0cd72117001ec1  $P/ThirdWingThinA17Part00.olean
INPUTS
for m in ThirdWingThinA17Part01 OfficialAfterThirdWingA17Second0925; do
  (
    exec 9<"$B/h3-recovery-tools/lean.lock"
    start=$(date +%s)
    flock -x 9
    while [ "$(awk '/MemAvailable/{print $2}' /proc/meminfo)" -lt 4450000 ]; do sleep 5; done
    printf '%s guardWaitSeconds=%s\n' "$m" "$(( $(date +%s) - start ))"
    cd "$B/h3-restored-v4"
    python3 "$W/run-process-metrics.py" timeout 170 lake env bash -c 'cd "$1"; exec lean -j1 -M3350 -DwarningAsError=true -o "$2.olean" "$2.lean"' invoke "$D" "$m" >"$D/$m.strict.log" 2>&1 || { cat "$D/$m.strict.log"; exit 1; }
    cat "$D/$m.strict.log"
    python3 "$W/run-process-metrics.py" timeout 170 lake env bash -c 'cd "$1"; exec leanchecker -v "$2"' invoke "$D" "$m" >"$D/$m.kernel.log" 2>&1 || { cat "$D/$m.kernel.log"; exit 1; }
    cat "$D/$m.kernel.log"
  )
done
cd "$D"
sha256sum -- *.lean *.olean *.strict.log *.kernel.log regenerate.sh > SHA256SUMS
cat SHA256SUMS
