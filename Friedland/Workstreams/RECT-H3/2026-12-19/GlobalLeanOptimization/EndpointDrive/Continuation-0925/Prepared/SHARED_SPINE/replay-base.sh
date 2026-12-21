#!/usr/bin/env bash
set -euo pipefail
B=$(realpath "${1:?workspace root}")
W=$(cd "$(dirname "$0")" && pwd)
AUX=${2:?directory with the accepted calculus-free FTA olean}
T=$B/h3-third-legacy-exact
R=$B/h3-durable-restart
export PATH="$B/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
export LEAN_PATH="$AUX:$B/h3-g9-third-exact/obj:$B/h3-spine-2247/obj:$B/h3-shared-spine-arithmetic/obj:$B/h3-centered-width-recovery/reduced-rank-budget-I/obj:/tmp/centered-width-recovery/obj:$B/h3-centered-next25/obj:$B/h3-centered-next42/obj:$B/h3-centered-next74/obj:$B/h3-sixone-eta-overlay/obj:$T/wide-analytic-obj:$T/archive-binary-obj:$T/obj:$B/h3-third-geometry-rehydrate/obj:$R/obj:$B/h3-recovery-publish/ThirdGap:$B/h3-g29-rehydrate/obj:$B/h3-band-rehydrate/obj"
m=OfficialCase3aBaseMinimum0925
cd "$B/h3-restored-v4"
python3 "$B/h3-g9-third-exact/run-process-metrics.py" lake env python3 "$R/replay_unit.py" \
 --project "$PWD" --source "$W/$m.lean" --objects "$W/obj" --store "$R/sealed" --lock "$B/h3-recovery-tools/lean.lock" \
 --recipe "$W/replay.sh" --timeout 65 --position Case3a:Official:Base:0925 \
 --input "$AUX/Case3aLocalStandardMinimum0925.olean" --input "$B/h3-g9-third-exact/obj/Case3aRootReduction0848.olean" \
 --decl RectangularH3.Backwards107.valid_case3a_high_base_minimum_0925 \
 --decl RectangularH3.Backwards107.official_case3a_high_base_minimum_0925
