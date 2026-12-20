#!/usr/bin/env bash
set -euo pipefail
B=$(realpath "${1:?workspace root}")
W=$B/h3-g9-third-exact
T=$B/h3-third-legacy-exact
R=$B/h3-durable-restart
export PATH="$B/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
export LEAN_PATH="/tmp/centered-width-recovery/obj:$B/h3-centered-next25/obj:$B/h3-centered-next42/obj:$B/h3-centered-next74/obj:$W/obj:$B/h3-sixone-eta-overlay/obj:$T/wide-analytic-obj:$T/archive-binary-obj:$T/obj:$B/h3-third-geometry-rehydrate/obj:$R/obj:$B/h3-recovery-publish/ThirdGap:$B/h3-g29-rehydrate/obj:$B/h3-band-rehydrate/obj:${LEAN_PATH:-}"
cd "$B/h3-restored-v4"
m=G29ResidualAfterPencilSpare0702
lake env python3 "$R/replay_unit.py" --project "$PWD" --source "$W/src/$m.lean" --objects "$W/obj" --store "$R/sealed" --lock "$B/h3-recovery-tools/lean.lock" --recipe "$W/replay-g29-after-pencil-0702.sh" --position G29:scope:after-all-pencil-spare \
  --input "$W/obj/OfficialAfterAllPencilSpare0243.olean" --input "$W/obj/G29LatestResidualRelevant0115.olean" \
  --decl RectangularH3.Backwards107.g29_in_scope_after_all_pencil_spare_0702 \
  --decl RectangularH3.Backwards107.g29_required_by_endpoint_0702
