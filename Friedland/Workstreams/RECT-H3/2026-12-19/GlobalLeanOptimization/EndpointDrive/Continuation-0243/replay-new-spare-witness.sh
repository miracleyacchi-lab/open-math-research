#!/usr/bin/env bash
set -euo pipefail
B=$1; W=$B/h3-g9-third-exact; R=$B/h3-durable-restart; T=$B/h3-third-legacy-exact
export LEAN_PATH="/tmp/centered-width-recovery/obj:$B/h3-centered-next25/obj:$B/h3-centered-next42/obj:$B/h3-centered-next74/obj:$W/obj:$B/h3-sixone-eta-overlay/obj:$T/wide-analytic-obj:$T/archive-binary-obj:$T/obj:$B/h3-third-geometry-rehydrate/obj:$R/obj:$B/h3-recovery-publish/ThirdGap:$B/h3-g29-rehydrate/obj:$B/h3-band-rehydrate/obj:${LEAN_PATH:-}"
export LEAN_PATH="$W/obj:$B/h3-sixone-eta-overlay/obj:$T/wide-analytic-obj:$T/archive-binary-obj:$T/obj:$B/h3-third-geometry-rehydrate/obj:$R/obj:$B/h3-recovery-publish/ThirdGap:$B/h3-g29-rehydrate/obj:$B/h3-band-rehydrate/obj:${LEAN_PATH:-}"
m=OfficialPencilSpareNewWitness0243
lake env python3 "$R/replay_unit.py" --project "$PWD" --source "$W/src/$m.lean" --objects "$W/obj" --store "$R/sealed" --lock "$B/h3-recovery-tools/lean.lock" --recipe "$B/h3-publish-0243/replay-new-spare-witness.sh" --position Official:all-remaining-pencil-spare --decl RectangularH3.Backwards107.old_scope_25_25_27_0243 --decl RectangularH3.Backwards107.new_spare_25_25_27_0243 --input "$W/obj/OfficialAfterAllPencilSpare0243.olean" --input "$T/obj/PencilWideGate.olean" --input "$T/obj/MidSpareCritical.olean"
