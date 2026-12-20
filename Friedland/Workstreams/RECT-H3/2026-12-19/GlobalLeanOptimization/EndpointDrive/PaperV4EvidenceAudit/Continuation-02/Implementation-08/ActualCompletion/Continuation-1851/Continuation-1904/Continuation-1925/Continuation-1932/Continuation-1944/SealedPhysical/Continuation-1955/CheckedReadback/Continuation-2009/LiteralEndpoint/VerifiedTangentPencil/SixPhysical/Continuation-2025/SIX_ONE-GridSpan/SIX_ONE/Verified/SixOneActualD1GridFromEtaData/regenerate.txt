#!/usr/bin/env bash
set -euo pipefail
B=$1; W=$B/h3-sixone-eta-overlay; R=$B/h3-durable-restart; O=$B/h3-band-rehydrate/obj; D=$B/h3-next-physical/FIRSTAXES
export LEAN_PATH="$W/obj:$O:$LEAN_PATH"
unit() {
  local path=$1 decl=$2 m; shift 2
  m=$(basename "$path" .lean)
  python3 "$R/replay_unit.py" --project "$PWD" --source "$path" --objects "$W/obj" --store "$R/sealed"     --lock "$B/h3-recovery-tools/lean.lock" --recipe "$W/replay-eta-overlay.sh"     --position "FIRSTAXES:exact-narrow-import:$m" --decl "RectangularH3.FirstAxes.SixOne.$decl" \
    "$@" > "$W/$m.log" 2>&1
}
unit "$W/src/SixOneOddBudgetD1.lean" odd_actual_budget_d1
unit "$W/src/SixOneD1Balanced.lean" odd_d1_balanced_bounds
unit "$D/SixOneActualD1GridFromEtaData.lean" actualD1_grid_from_eta_data --input "$O/SixOneActualD1EtaDataThin.olean" \
  --input "$O/SixOneActualViaEta.olean" --input "$W/obj/SixOneOddBudgetD1.olean" --input "$W/obj/SixOneD1Balanced.olean"
unit "$D/SixOneActualD1EtaDataThinExists.lean" actualD1_eta_data_thin_exists --input "$O/SixOneActualLiteralSubbanks.olean" \
  --input "$O/SixOneActualPivotPhysicalOutput.olean" --input "$O/SixOneActualD1ZeroEta.olean" \
  --input "$O/SixOneActualD1EtaDataThin.olean" --input "$W/obj/SixOneOddBudgetD1.olean" --input "$W/obj/SixOneD1Balanced.olean"
unit "$D/SixOneActualUnconditionalGrid.lean" actualD1_grid_unconditional --input "$W/obj/SixOneActualD1EtaDataThinExists.olean" \
  --input "$W/obj/SixOneActualD1GridFromEtaData.olean" --input "$W/obj/SixOneOddBudgetD1.olean" --input "$W/obj/SixOneD1Balanced.olean"
unit "$D/SixOneActualCriticalGrid.lean" actualSixOne_critical_grid --input "$W/obj/SixOneActualUnconditionalGrid.olean" \
  --input "$O/SixOneLiteralWidthFromDeficit.olean" --input "$W/obj/SixOneOddBudgetD1.olean" --input "$W/obj/SixOneD1Balanced.olean"
