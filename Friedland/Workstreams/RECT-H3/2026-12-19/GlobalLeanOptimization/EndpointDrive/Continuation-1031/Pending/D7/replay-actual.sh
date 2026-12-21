#!/usr/bin/env bash
set -euo pipefail
B=$(realpath "${1:?workspace root}"); U=$(realpath "${2:?accepted AxisGraph overlay}")
D=$(cd "$(dirname "$0")" && pwd); m=Case3aD7Actual1031
T=$B/h3-third-legacy-exact
R=$B/h3-durable-restart
W=$B/h3-g9-third-exact
export PATH="$B/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
export LEAN_PATH="$D/obj:/tmp/h3-case3a-odd-0959/obj:/tmp/h3-case3a-two-0941/obj:$U:$B/h3-spine-2247/obj:$B/h3-shared-spine-arithmetic/obj:$B/h3-centered-width-recovery/reduced-rank-budget-I/obj:/tmp/centered-width-recovery/obj:$B/h3-centered-next25/obj:$B/h3-centered-next42/obj:$B/h3-centered-next74/obj:$W/obj:$B/h3-sixone-eta-overlay/obj:$T/wide-analytic-obj:$T/archive-binary-obj:$T/obj:$B/h3-third-geometry-rehydrate/obj:$R/obj:$B/h3-recovery-publish/ThirdGap:$B/h3-g29-rehydrate/obj:$B/h3-band-rehydrate/obj"
cd "$B/h3-restored-v4"
python3 "$W/run-process-metrics.py" lake env python3 "$R/replay_unit.py" \
  --project "$PWD" --source "$D/$m.lean" --objects "$D/obj" --store "$R/sealed" --lock "$B/h3-recovery-tools/lean.lock" \
  --recipe "$D/replay-actual.sh" --timeout 45 --position Case3a:D7Actual:1031 \
  --input "$D/obj/Case3aD7Chart1031.olean" \
  --input /tmp/h3-case3a-odd-0959/obj/OddSecondOverlap1000.olean \
  --decl RectangularH3.Case3aD7.grid_13_36_360_of_scaled_1031
