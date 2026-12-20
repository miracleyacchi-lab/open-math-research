#!/usr/bin/env bash
set -euo pipefail
B=$1; W=$B/h3-g9-third-exact; R=$B/h3-durable-restart; T=$B/h3-third-legacy-exact
export LEAN_PATH="/tmp/centered-width-recovery/obj:$B/h3-centered-next25/obj:$B/h3-centered-next42/obj:$B/h3-centered-next74/obj:$W/obj:$B/h3-sixone-eta-overlay/obj:$T/wide-analytic-obj:$T/archive-binary-obj:$T/obj:$B/h3-third-geometry-rehydrate/obj:$R/obj:$B/h3-recovery-publish/ThirdGap:$B/h3-g29-rehydrate/obj:$B/h3-band-rehydrate/obj:${LEAN_PATH:-}"
export LEAN_PATH="$W/obj:$B/h3-sixone-eta-overlay/obj:$T/wide-analytic-obj:$T/archive-binary-obj:$T/obj:$B/h3-third-geometry-rehydrate/obj:$R/obj:$B/h3-recovery-publish/ThirdGap:$B/h3-g29-rehydrate/obj:$B/h3-band-rehydrate/obj:${LEAN_PATH:-}"
m=OfficialAfterCenteredSevenWidths0115
args=()
for f in "$W/obj/OfficialAfterThirdWingA15Third0024.olean" "$B/h3-centered-next25/obj/CenteredPaired25_26_80Selection.olean" "$B/h3-centered-next42/obj/CenteredPaired42_73_193Selection.olean" "$B/h3-centered-next74/obj/CenteredPaired42_74_196Selection.olean" /tmp/centered-width-recovery/obj/CenteredPaired{41_43_138,41_58_166,41_77_199,42_55_161}Selection.olean; do
  args+=(--input "$f")
done
lake env python3 "$R/replay_unit.py" --project "$PWD" --source "$W/src/$m.lean" --objects "$W/obj" --store "$R/sealed" --lock "$B/h3-recovery-tools/lean.lock" --recipe "$W/replay-centered-seven-0115.sh" --position Centered:official-root-seven-accepted-leaves --decl RectangularH3.Backwards107.valid_centered_seven_paired_0115 --decl RectangularH3.Backwards107.official_after_centered_seven_paired_ends_0115 "${args[@]}"
