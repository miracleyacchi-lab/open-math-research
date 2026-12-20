#!/usr/bin/env bash
set -euo pipefail
B=$(realpath "${1:?workspace root}")
W=$B/h3-g9-third-exact
T=$B/h3-third-legacy-exact
R=$B/h3-durable-restart
export PATH="$B/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
export LEAN_PATH="/tmp/centered-width-recovery/obj:$B/h3-centered-next25/obj:$B/h3-centered-next42/obj:$B/h3-centered-next74/obj:$W/obj:$B/h3-sixone-eta-overlay/obj:$T/wide-analytic-obj:$T/archive-binary-obj:$T/obj:$B/h3-third-geometry-rehydrate/obj:$R/obj:$B/h3-recovery-publish/ThirdGap:$B/h3-g29-rehydrate/obj:$B/h3-band-rehydrate/obj:${LEAN_PATH:-}"
cd "$B/h3-restored-v4"
m=BoundaryMatchingLiveCertificates0702
args=()
while read -r d; do args+=(--decl "RectangularH3.Backwards107.$d"); done < <(awk '/^#print axioms/{print $3}' "$W/src/$m.lean")
lake env python3 "$R/replay_unit.py" --project "$PWD" --source "$W/src/$m.lean" --objects "$W/obj" --store "$R/sealed" --lock "$B/h3-recovery-tools/lean.lock" --recipe "$W/replay-matching-live-0702.sh" --position Official:all-boundary-matching --input "$W/obj/OfficialAfterAllBoundaryMatching0702.olean" --input "$W/obj/G29ResidualAfterPencilSpare0702.olean" "${args[@]}"
