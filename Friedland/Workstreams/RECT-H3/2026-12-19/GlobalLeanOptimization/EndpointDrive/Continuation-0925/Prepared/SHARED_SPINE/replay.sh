#!/usr/bin/env bash
set -euo pipefail
B=$(realpath "${1:?workspace root}")
W=$(cd "$(dirname "$0")" && pwd)
AUX=${2:?directory with the accepted calculus-free FTA olean}
FIRST=${3:?directory with accepted Third Wing first group}
SECOND=${4:?directory with accepted Third Wing second group}
T=$B/h3-third-legacy-exact
R=$B/h3-durable-restart
export PATH="$B/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
export LEAN_PATH="$AUX:$FIRST:$SECOND:$B/h3-g9-third-exact/obj:$B/h3-spine-2247/obj:$B/h3-shared-spine-arithmetic/obj:$B/h3-centered-width-recovery/reduced-rank-budget-I/obj:/tmp/centered-width-recovery/obj:$B/h3-centered-next25/obj:$B/h3-centered-next42/obj:$B/h3-centered-next74/obj:$B/h3-sixone-eta-overlay/obj:$T/wide-analytic-obj:$T/archive-binary-obj:$T/obj:$B/h3-third-geometry-rehydrate/obj:$R/obj:$B/h3-recovery-publish/ThirdGap:$B/h3-g29-rehydrate/obj:$B/h3-band-rehydrate/obj"
m=OfficialCase3aAfterA17Minimum0925
cd "$B/h3-restored-v4"
python3 "$B/h3-g9-third-exact/run-process-metrics.py" lake env python3 "$R/replay_unit.py" \
 --project "$PWD" --source "$W/$m.lean" --objects "$W/obj" --store "$R/sealed" --lock "$B/h3-recovery-tools/lean.lock" \
 --recipe "$W/replay.sh" --timeout 65 --position Case3a:Official:AfterA17:0925 \
 --input "$AUX/Case3aComplexFtaMinimum0925.olean" --input "$B/h3-g9-third-exact/obj/Case3aLocalAbstract0848.olean" \
 --input "$FIRST/OfficialAfterThirdWingA17First0910.olean" --input "$SECOND/OfficialAfterThirdWingA17Second0925.olean" \
 --decl RectangularH3.Backwards107.valid_case3a_high_minimum_0925 \
 --decl RectangularH3.Backwards107.official_case3a_high_minimum_0925 \
 --decl RectangularH3.Backwards107.official_after_a17_and_case3a_high_0925
