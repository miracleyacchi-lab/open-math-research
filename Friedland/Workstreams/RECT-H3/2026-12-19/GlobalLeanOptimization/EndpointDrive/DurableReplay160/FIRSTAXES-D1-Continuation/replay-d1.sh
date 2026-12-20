#!/usr/bin/env bash
set -euo pipefail
BASE=$1; D=$BASE/h3-next-physical/FIRSTAXES; B=$BASE/h3-band-rehydrate; R=$BASE/h3-durable-restart
for x in "SixOneCauchyD1 - cauchy_d1_zero cauchy_d1_mulVec_injective" "SixOneD1ClusterMinor SixOneCauchyD1 d1Cluster_det_ne_zero" "SixOneD1CommonMinor SixOneD1ClusterMinor d1_common_cluster_minors"; do
  read -ra parts <<< "$x"; m=${parts[0]}; source=${parts[1]}; args=()
  if [ "$source" != "-" ]; then args+=(--input "$D/$source.lean" --input "$B/obj/$source.olean"); fi
  for th in "${parts[@]:2}"; do args+=(--decl "RectangularH3.FirstAxes.SixOne.$th"); done
  python3 "$R/replay_unit.py" --project "$PWD" --source "$D/$m.lean" --objects "$B/obj" --store "$R/sealed" --lock "$BASE/h3-recovery-tools/lean.lock" --recipe "$D/cauchy-recipe.txt" --position "FIRSTAXES:d1:$m" "${args[@]}" | tee "$D/$m.replay.log"
done
