set -euo pipefail
B=$PWD
W=$B/h3-g9-third-exact
T=$B/h3-third-legacy-exact
R=$B/h3-durable-restart
export PATH="$B/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
export LEAN_PATH="$B/h3-complex-instance-native/obj:$B/h3-spine-2247/obj:$B/h3-shared-spine-arithmetic/obj:$B/h3-centered-width-recovery/reduced-rank-budget-I/obj:/tmp/centered-width-recovery/obj:$B/h3-centered-next25/obj:$B/h3-centered-next42/obj:$B/h3-centered-next74/obj:$W/obj:$B/h3-sixone-eta-overlay/obj:$T/wide-analytic-obj:$T/archive-binary-obj:$T/obj:$B/h3-third-geometry-rehydrate/obj:$R/obj:$B/h3-recovery-publish/ThirdGap:$B/h3-g29-rehydrate/obj:$B/h3-band-rehydrate/obj:${LEAN_PATH:-}"
case3a_obj="$W/obj/Case3aLocalAbstract0848.olean"
complex_obj="$B/h3-complex-instance-native/obj/Mathlib/Analysis/Complex/Polynomial/Basic.olean"
if [ ! -s "$complex_obj" ]; then complex_obj="$B/h3-restored-v4/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Analysis/Complex/Polynomial/Basic.olean"; fi
sha256sum -- "$case3a_obj" "$complex_obj"
wait_start=$(date +%s)
exec 9<"$B/h3-recovery-tools/lean.lock"
flock -x 9
while [ "$(awk '/MemAvailable/{print $2}' /proc/meminfo)" -lt 4450000 ]; do sleep 5; done
printf 'guardWaitSeconds=%s memAvailableKiB=%s\n' "$(( $(date +%s)-wait_start ))" "$(awk '/MemAvailable/{print $2}' /proc/meminfo)"
cd "$B/h3-restored-v4"
python3 "$W/run-process-metrics.py" timeout 170 lake env lean -j1 -M3350 -DwarningAsError=true --stdin <<'PROOF'
import Case3aLocalAbstract0848
import Mathlib.Analysis.Complex.Polynomial.Basic
PROOF
