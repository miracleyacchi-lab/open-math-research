#!/usr/bin/env bash
set -euo pipefail
B=$1; W=$B/h3-sixone-eta-overlay; R=$B/h3-durable-restart; O=$B/h3-band-rehydrate/obj; T=$B/h3-third-legacy-exact
export LEAN_PATH="$T/wide-analytic-obj:$T/archive-binary-obj:$W/obj:$O:$T/obj:$B/h3-third-geometry-rehydrate/obj:$R/obj:$B/h3-recovery-publish/ThirdGap:$B/h3-g29-rehydrate/obj:$LEAN_PATH"
m=OfficialAfterThirdAnalyticNext
python3 "$R/replay_unit.py" --project "$PWD" --source "$W/src/$m.lean" --objects "$W/obj" --store "$R/sealed"  --lock "$B/h3-recovery-tools/lean.lock" --recipe "$W/replay-official-after-third-analytic.sh"  --position ThirdGap:official-scope-after-wide-or-four --decl RectangularH3.Backwards107.official_after_archive_binary_and_third_analytic_ends  --decl RectangularH3.Backwards107.thirdWideOrFourHit_valid --input "$W/obj/OfficialAfterArchiveBinary.olean" --input "$T/wide-analytic-obj/EarlyThirdAnalyticGrid100.olean" --input "$T/wide-analytic-obj/ThirdFourGrid103.olean"
