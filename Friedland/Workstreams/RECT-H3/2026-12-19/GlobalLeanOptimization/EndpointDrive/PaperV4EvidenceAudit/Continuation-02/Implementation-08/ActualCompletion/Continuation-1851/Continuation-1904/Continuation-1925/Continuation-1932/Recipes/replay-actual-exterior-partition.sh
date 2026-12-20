#!/usr/bin/env bash
set -eu
B=$1; R=$B/h3-durable-restart; D=$B/h3-next-physical/FIRSTAXES; O=$B/h3-band-rehydrate/obj
python3 "$R/replay_unit.py" --project "$PWD" --source "$D/SixOneActualExteriorPartition.lean" --objects "$O" --store "$R/sealed" --lock "$B/h3-recovery-tools/lean.lock" --recipe "$D/replay-actual-exterior-partition.sh" --position FIRSTAXES:actual-exterior-partition --input "$O/SixOneActualOtherDonorFree.olean" --input "$O/SixOneD1SourceLabels.olean" --decl RectangularH3.FirstAxes.SixOne.actualD1ExteriorOther_card > "$D/SixOneActualExteriorPartition.native.log" 2>&1
