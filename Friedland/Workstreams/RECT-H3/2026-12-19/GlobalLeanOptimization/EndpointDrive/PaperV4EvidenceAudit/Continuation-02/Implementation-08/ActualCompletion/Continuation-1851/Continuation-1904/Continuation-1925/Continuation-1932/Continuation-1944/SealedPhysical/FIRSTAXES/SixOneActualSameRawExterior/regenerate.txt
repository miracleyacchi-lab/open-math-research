#!/usr/bin/env bash
set -eu
B=$1; D=$B/h3-next-physical/FIRSTAXES; R=$B/h3-durable-restart; O=$B/h3-band-rehydrate/obj
for spec in "SixOneLocalReceiverFreeWithDonorOnto local_receiver_free_with_donor_onto SixOneActualOrdinary143 SixOneCommonSurj140" "SixOneActualCompleteAllExterior actualD1_complete_all_exterior SixOneLocalReceiverFreeWithDonorOnto SixOneActualExteriorPartition" "SixOneActualSameRawExterior actualD1_same_raw_then_complete_exterior SixOneActualCompleteAllExterior SixOneActualRawSourceMinorRank SixOneActualSourceExteriorPreservation SixOneActualSourceStackOpen SixOneActualEvaluatedRawFrames"; do
 read -ra f <<<"$spec"; m=${f[0]}; a=(); for dep in "${f[@]:2}"; do a+=(--input "$O/$dep.olean"); done
 begin=$SECONDS; until [ -s "$D/$m.lean" ];do [ $((SECONDS-begin)) -lt 450 ] || exit 2; sleep 3;done
 for dep in "${f[@]:2}"; do begin=$SECONDS; until [ -s "$O/$dep.olean" ]; do [ $((SECONDS-begin)) -lt 450 ] || exit 2; sleep 3; done; done
 python3 "$R/replay_unit.py" --project "$PWD" --source "$D/$m.lean" --objects "$O" --store "$R/sealed" --lock "$B/h3-recovery-tools/lean.lock" --recipe "$D/replay-actual-completion-run.sh" --position "FIRSTAXES:physical-completion:$m" "${a[@]}" --decl "RectangularH3.FirstAxes.SixOne.${f[1]}" > "$D/$m.native.log" 2>&1
done
