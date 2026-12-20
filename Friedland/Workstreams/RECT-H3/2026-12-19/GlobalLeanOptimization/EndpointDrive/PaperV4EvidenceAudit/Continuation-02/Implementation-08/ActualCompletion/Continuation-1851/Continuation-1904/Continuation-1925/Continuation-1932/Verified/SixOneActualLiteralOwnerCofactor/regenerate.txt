#!/usr/bin/env bash
set -eu
B=$1; R=$B/h3-durable-restart; D=$B/h3-next-physical/FIRSTAXES; O=$B/h3-band-rehydrate/obj
for spec in "SixOneRawOwnerThreeRestrictions rawOwner_realize_three_restrictions SixOneCommonOwnerChart SixOneRawEvenWeights" "SixOneLiteralCommonFirstOmission literal_common_first_deleted_onto_kernel SixOneOnesJointSpecialization SixOneCommonFirstPivot" "SixOneActualLiteralOwnerCofactor actualD1_raw_frames_with_literal_cofactor SixOneActualASourceRank SixOneRawOwnerThreeRestrictions SixOneLiteralCommonFirstOmission" "SixOneActualSourceRawMinorWitness actualD1_sourceOnly_raw_minor_witness SixOneActualLiteralOwnerCofactor" "SixOneActualASharedSourceMinor actualD1A_source_nonzero_shared SixOneActualSourceRawMinorWitness SixOneSourceSharedSubst" "SixOneActualBSharedSourceMinor actualD1B_source_nonzero_shared SixOneActualASharedSourceMinor SixOneActualBSourceRank"; do
 read -ra f <<<"$spec"; m=${f[0]}; args=(); for dep in "${f[@]:2}"; do args+=(--input "$O/$dep.olean"); done
 while [ ! -s "$D/$m.lean" ]; do sleep 2; done
 python3 "$R/replay_unit.py" --project "$PWD" --source "$D/$m.lean" --objects "$O" --store "$R/sealed" --lock "$B/h3-recovery-tools/lean.lock" --recipe "$D/replay-actual-owner-cofactor.sh" --position "FIRSTAXES:actual-owner-cofactor:$m" --decl "RectangularH3.FirstAxes.SixOne.${f[1]}" "${args[@]}" > "$D/$m.native.log" 2>&1
done
