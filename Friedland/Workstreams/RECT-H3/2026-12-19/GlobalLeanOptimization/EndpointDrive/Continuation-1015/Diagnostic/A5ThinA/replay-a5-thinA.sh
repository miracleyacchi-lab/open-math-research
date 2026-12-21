#!/usr/bin/env bash
set -euo pipefail
B=$(realpath "${1:?workspace root}")
W=$(cd "$(dirname "$0")" && pwd)
AUX="${2:?directory with accepted min modulus Valid}"
T=$B/h3-third-legacy-exact
R=$B/h3-durable-restart
P=$B/h3-g9-third-exact
export PATH="$B/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
export LEAN_PATH="$W/obj:$B/h3-case3a-direct-four-0959.9TCnsG/obj:$AUX:$B/h3-complex-instance-native/obj:$B/h3-spine-2247/obj:$B/h3-shared-spine-arithmetic/obj:$B/h3-centered-width-recovery/reduced-rank-budget-I/obj:/tmp/centered-width-recovery/obj:$B/h3-centered-next25/obj:$B/h3-centered-next42/obj:$B/h3-centered-next74/obj:$P/obj:$B/h3-sixone-eta-overlay/obj:$T/wide-analytic-obj:$T/archive-binary-obj:$T/obj:$B/h3-third-geometry-rehydrate/obj:$R/obj:$B/h3-recovery-publish/ThirdGap:$B/h3-g29-rehydrate/obj:$B/h3-band-rehydrate/obj"
m=OfficialHighAfterDirectFourA5ThinA1015
cd "$B/h3-restored-v4"
python3 "$P/run-process-metrics.py" lake env python3 "$R/replay_unit.py" \
  --project "$PWD" --source "$W/$m.lean" --objects "$W/obj" --store "$W/sealed" --lock "$B/h3-recovery-tools/lean.lock" \
  --recipe "$W/replay-a5-thinA.sh" --timeout 65 --position Case3a:Official:DirectFourA5ThinA:1015 \
  --input "$B/h3-case3a-direct-four-0959.9TCnsG/obj/OfficialHighAfterDirectFour0959.olean" --input "$T/wide-analytic-obj/ThirdShortShiftPlan103.olean" --input "$T/wide-analytic-obj/ThirdCanonicalActualPacketWidth103.olean" \
  --decl RectangularH3.Backwards107.thirdA5Ge40ThinA_valid_1015 --decl RectangularH3.Backwards107.official_high_after_direct_four_a5_thinA_1015
