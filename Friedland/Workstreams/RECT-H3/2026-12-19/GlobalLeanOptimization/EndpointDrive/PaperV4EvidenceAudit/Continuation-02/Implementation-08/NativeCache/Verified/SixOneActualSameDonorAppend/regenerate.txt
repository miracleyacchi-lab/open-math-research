#!/usr/bin/env bash
set -euo pipefail
BASE=$1; D=$BASE/h3-next-physical/FIRSTAXES; B=$BASE/h3-band-rehydrate; R=$BASE/h3-durable-restart
NS=RectangularH3.FirstAxes.SixOne
for spec in "SixOneLiteralOrdinaryAB $NS.literalOrdinaryA_mem $NS.literalOrdinaryB_mem $NS.literalOrdinaryA_readback $NS.literalOrdinaryB_readback"  "SixOneLiteralSubbank SixOneLiteralSubbank.use_projected_physical_subbank SixOneLiteralSubbank.extend_kernel_in_physical_subbank SixOneOwnThirdLift.ownThird_from_B"  "SixOneThirdRemoved SixOneThirdRemoved.thirdQ_kernel"  "SixOneLiteralIntegratedM $NS.actualSixOneM_hActual $NS.actualSixOneM_hfactor $NS.actualSixOneM_howner"; do
 read -ra f <<< "$spec"; m=${f[0]}; args=()
 for th in "${f[@]:1}"; do args+=(--decl "$th"); done
 python3 "$R/replay_unit.py" --project "$PWD" --source "$D/$m.lean" --objects "$B/obj" --store "$R/sealed" --lock "$BASE/h3-recovery-tools/lean.lock" --recipe "$D/replay-native-M.sh" --position "FIRSTAXES:physical:$m" "${args[@]}" > "$D/$m.native.log" 2>&1
done
