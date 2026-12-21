#!/usr/bin/env bash
set -euo pipefail
B=${1:?workspace root}
S=${2:?staging dir}
L="$B/h3-recovery-tools/lean.lock"
W=$B/h3-g9-third-exact
T=$B/h3-third-legacy-exact
R=$B/h3-durable-restart
V=${3:-/tmp/h3-third-wing-a17-first-9Ijcm2}
export PATH="$B/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
export LEAN_PATH="$S/obj:$V:$B/h3-complex-instance-native/obj:$B/h3-spine-2247/obj:$B/h3-shared-spine-arithmetic/obj:$B/h3-centered-width-recovery/reduced-rank-budget-I/obj:/tmp/centered-width-recovery/obj:$B/h3-centered-next25/obj:$B/h3-centered-next42/obj:$B/h3-centered-next74/obj:$W/obj:$B/h3-sixone-eta-overlay/obj:$T/wide-analytic-obj:$T/archive-binary-obj:$T/obj:$B/h3-third-geometry-rehydrate/obj:$R/obj:$B/h3-recovery-publish/ThirdGap:$B/h3-g29-rehydrate/obj:$B/h3-band-rehydrate/obj:${LEAN_PATH:-}"
export S B
cd "$B/h3-restored-v4"
lake env flock -w 180 "$L" bash -c '
  set -euo pipefail
  cd "$S/src"
  n=OfficialAfterA17SecondAndCase3aLowInteger0925
  awk "/^MemAvailable:/ {print \$2; exit}" /proc/meminfo > "$S/log/$n.mem"
  test "$(cat "$S/log/$n.mem")" -ge 4450000
  timeout 130 python3 "$B/h3-g9-third-exact/run-process-metrics.py" lean -j2 -M3350 -DwarningAsError=true -o "$S/obj/$n.olean" "$n.lean" > "$S/log/$n.strict" 2>&1
  timeout 130 python3 "$B/h3-g9-third-exact/run-process-metrics.py" leanchecker -v "$n" > "$S/log/$n.kernel" 2>&1
  grep -E "sorryAx|Lean.ofReduceBool|native_decide|exit.: [1-9]" "$S/log/$n.strict" "$S/log/$n.kernel" && exit 1 || true
  sha256sum "$n.lean" "$S/obj/$n.olean" "$S/log/$n.strict" "$S/log/$n.kernel" > "$S/log/$n.accepted"
'
