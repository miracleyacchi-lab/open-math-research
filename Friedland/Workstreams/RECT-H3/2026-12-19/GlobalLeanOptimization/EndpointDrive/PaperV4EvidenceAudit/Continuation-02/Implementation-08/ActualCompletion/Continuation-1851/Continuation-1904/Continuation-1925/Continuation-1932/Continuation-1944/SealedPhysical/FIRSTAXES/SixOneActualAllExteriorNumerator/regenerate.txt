#!/usr/bin/env bash
set -eu
B=$1; D=$B/h3-next-physical/FIRSTAXES; R=$B/h3-durable-restart; O=$B/h3-band-rehydrate/obj
python3 "$R/replay_unit.py" --project "$PWD" --source "$D/SixOneActualAllExteriorNumerator.lean" --objects "$O" --store "$R/sealed" --lock "$B/h3-recovery-tools/lean.lock" --recipe "$D/replay-all-exterior-numerator.sh" --position FIRSTAXES:literal-all-exterior-numerator --input "$O/SixOneActualExteriorPartition.olean" --input "$O/SixOneActualASharedSourceMinor.olean" --decl RectangularH3.FirstAxes.SixOne.actualD1OtherOrdinaryNumerator_eval > "$D/SixOneActualAllExteriorNumerator.native.log" 2>&1
