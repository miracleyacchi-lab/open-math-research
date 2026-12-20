#!/usr/bin/env bash
set -euo pipefail
base=$(realpath "$1"); shift
D="$base/h3-next-physical/BAND"; B="$base/h3-band-rehydrate"; R="$base/h3-durable-restart"
for r in "$@"; do
  [[ "$r" =~ ^[1-9][0-9]*$ && "$r" -lt 135 ]]
  mod="BandPairPilotRow$r"
  python3 "$R/replay_unit.py" --project "$PWD" --source "$D/pair-rows/source/$mod.lean" \
    --objects "$B/obj" --store "$R/sealed" --lock "$base/h3-recovery-tools/lean.lock" \
    --recipe "$D/emit_pair_row.py" --input "$D/pair-rows/ROWS-SHA256.tsv" \
    --input "$B/src/BandActualFront.lean" --input "$B/obj/BandActualFront.olean" \
    --position "BAND:13x13x95:literal-pair-row$r" --decl "RectangularH3.LowDeficit.BAND.literal_pair_pilot_row$r"
done
