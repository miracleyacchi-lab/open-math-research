#!/usr/bin/env bash
set -eu
B=$1; D=$B/h3-next-physical/FIRSTAXES; R=$B/h3-durable-restart; O=$B/h3-band-rehydrate/obj
for spec in "SixOneRawOwnerPairNumerator rawOwnerPairNumerator_restrict_onto,rawOwnerPairNumerator_minor_ne SixOneRawOwnerThreeRestrictions SixOneOwnerProjectionOpen" "SixOneActualSourceStackOpen actualD1_source_minor_on_literal_frame_open SixOneRawOwnerPairNumerator SixOneSourceSharedSubst" "SixOneActualEvaluatedRawFrames sourceSharedActualThird_quotient SixOneSourceSharedThird SixOneActualExteriorThirdLift" "SixOneActualRawSourceMinorRank actualD1_raw_source_minor_rank SixOneActualASharedSourceMinor SixOneRawOwnerPairNumerator" "SixOneActualSourceExteriorPreservation actualD1_source_readback_after_exterior_completion SixOneActualExteriorPartition SixOneSourceOnlyRawMinor"; do
 read -ra f <<<"$spec"; m=${f[0]}; a=(); for dep in "${f[@]:2}"; do a+=(--input "$O/$dep.olean"); done
 IFS=, read -ra ds <<<"${f[1]}"; for d in "${ds[@]}";do a+=(--decl "RectangularH3.FirstAxes.SixOne.$d");done
 while [ ! -s "$D/$m.lean" ]; do sleep 2; done
 python3 "$R/replay_unit.py" --project "$PWD" --source "$D/$m.lean" --objects "$O" --store "$R/sealed" --lock "$B/h3-recovery-tools/lean.lock" --recipe "$D/replay-actual-exterior-run.sh" --position "FIRSTAXES:exterior-actual-bridge:$m" "${a[@]}" > "$D/$m.native.log" 2>&1
done
