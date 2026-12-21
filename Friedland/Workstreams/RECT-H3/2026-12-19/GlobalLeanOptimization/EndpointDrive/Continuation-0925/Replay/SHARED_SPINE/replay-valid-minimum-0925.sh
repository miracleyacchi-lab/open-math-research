#!/usr/bin/env bash
set -euo pipefail
B=$(realpath "${1:?workspace root}")
W=$(cd "$(dirname "$0")" && pwd)
T=$B/h3-third-legacy-exact
R=$B/h3-durable-restart
export PATH="$B/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
export LEAN_PATH="$W/obj:$B/h3-g9-third-exact/obj:$B/h3-spine-2247/obj:$B/h3-shared-spine-arithmetic/obj:$B/h3-centered-width-recovery/reduced-rank-budget-I/obj:/tmp/centered-width-recovery/obj:$B/h3-centered-next25/obj:$B/h3-centered-next42/obj:$B/h3-centered-next74/obj:$B/h3-sixone-eta-overlay/obj:$T/wide-analytic-obj:$T/archive-binary-obj:$T/obj:$B/h3-third-geometry-rehydrate/obj:$R/obj:$B/h3-recovery-publish/ThirdGap:$B/h3-g29-rehydrate/obj:$B/h3-band-rehydrate/obj"
cd "$B/h3-restored-v4"
m="${2:?module}"
case "$m" in
  Case3aComplexFtaMinimum0925)
    decl=case3a_complex_alg_closed_minimum_0925; inputs=() ;;
  Case3aLocalStandardMinimum0925)
    decl=case3a_local_grid_minimum_0925
    inputs=(--input "$B/h3-g9-third-exact/obj/Case3aLocalAbstract0848.olean" --input "$W/obj/Case3aComplexFtaMinimum0925.olean") ;;
  Case3aValidMinimum0925)
    decl=valid_case3a_high_split_minimum_0925
    inputs=(--input "$T/obj/ThirdOfficialAfterRestored387Ends.olean" --input "$W/obj/Case3aLocalStandardMinimum0925.olean") ;;
  *) exit 2 ;;
esac
python3 "$B/h3-g9-third-exact/run-process-metrics.py" lake env python3 "$R/replay_unit.py" --project "$PWD" --source "$W/src/$m.lean" --objects "$W/obj" --store "$W/sealed" --lock "$B/h3-recovery-tools/lean.lock" --recipe "$W/replay-valid-minimum-0925.sh" --timeout 65 --position Case3a:MinFta:0925 --decl "RectangularH3.Backwards107.$decl" "${inputs[@]}"
