#!/usr/bin/env bash
set -eu
B=$1; D=$B/h3-next-physical/FIRSTAXES; R=$B/h3-durable-restart; O=$B/h3-band-rehydrate/obj
python3 "$R/replay_unit.py" --project "$PWD" --source "$D/SixOneActualSourceRankFromPacket.lean" --objects "$O" --store "$R/sealed" --lock "$B/h3-recovery-tools/lean.lock" --recipe "$D/replay-source-only-active-rank.sh" --position FIRSTAXES:actual-source-packet-rank --input "$O/SixOneSourceOnlyRawMinor.olean" --input "$O/SixOneActualOrdinary143.olean" --decl RectangularH3.FirstAxes.SixOne.actualSourceOnly_rank_from_active_packet > "$D/SixOneActualSourceRankFromPacket.native.log" 2>&1
