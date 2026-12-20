#!/usr/bin/env bash
set -euo pipefail
B=$1; W=$B/h3-sixone-eta-overlay; R=$B/h3-durable-restart; O=$B/h3-band-rehydrate/obj; T=$B/h3-third-legacy-exact
export LEAN_PATH="$T/archive-binary-obj:$W/obj:$O:$T/obj:$B/h3-third-geometry-rehydrate/obj:$R/obj:$B/h3-recovery-publish/ThirdGap:$B/h3-g29-rehydrate/obj:$LEAN_PATH"
m=OfficialAfterArchiveBinary
python3 "$R/replay_unit.py" --project "$PWD" --source "$W/src/$m.lean" --objects "$W/obj" --store "$R/sealed"  --lock "$B/h3-recovery-tools/lean.lock" --recipe "$W/replay-official-after-archive-binary.sh"  --position ThirdGap:official-scope-after-archive-binary --decl RectangularH3.Backwards107.official_after_g9_and_archive_binary_ends  --decl RectangularH3.Backwards107.archive_binary_outside_screens --input "$T/archive-binary-obj/BinaryThird9919108.olean" --input "$W/obj/OfficialAfterG9Pure.olean"
