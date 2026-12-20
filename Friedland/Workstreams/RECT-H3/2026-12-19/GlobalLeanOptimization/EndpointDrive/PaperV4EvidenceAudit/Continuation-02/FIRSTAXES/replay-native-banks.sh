#!/usr/bin/env bash
set -euo pipefail
BASE=$1; D=$BASE/h3-next-physical/FIRSTAXES; B=$BASE/h3-band-rehydrate; R=$BASE/h3-durable-restart
for tick in $(seq 1 80); do
 [ ! -s "$B/obj/SixOneGenuineArms142.olean" ] || break
 sleep 10
done
test -s "$B/obj/SixOneGenuineArms142.olean"
for spec in "SixOneLiteralOwnC literalOwnC_actual literalOwnC_howner" "SixOneLiteralBCBank literalBCBank_mem literalBCBank_readback"; do
 read -ra f <<< "$spec"; m=${f[0]}; args=()
 for th in "${f[@]:1}"; do args+=(--decl "RectangularH3.FirstAxes.SixOne.$th"); done
 python3 "$R/replay_unit.py" --project "$PWD" --source "$D/$m.lean" --objects "$B/obj" --store "$R/sealed" --lock "$BASE/h3-recovery-tools/lean.lock" --recipe "$D/pinned/SOURCE-PINS.tsv" --input "$D/pinned/SixOneGenuineArms142.lean" --input "$B/obj/SixOneGenuineArms142.olean" --input "$D/SixOneLiteralOwner.lean" --input "$B/obj/SixOneLiteralOwner.olean" --position "FIRSTAXES:physical:$m" "${args[@]}" > "$D/$m.native.log" 2>&1
done
