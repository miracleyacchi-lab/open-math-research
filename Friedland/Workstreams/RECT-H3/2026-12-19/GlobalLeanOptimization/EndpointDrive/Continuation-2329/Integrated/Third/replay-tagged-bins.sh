#!/usr/bin/env bash
set -euo pipefail
B=$1; W=$B/h3-g9-third-exact; R=$B/h3-durable-restart
m=ThirdG9TaggedPairedBins
lake env python3 "$R/replay_unit.py" --project "$PWD" --source "$W/src/$m.lean" --objects "$W/obj" --store "$R/sealed" --lock "$B/h3-recovery-tools/lean.lock" --recipe "$W/replay-tagged-bins.sh" --position G9:tagged-paired-bin-and-clean-bridge  --decl RectangularH3.ThirdG9.paired_bin_split_after_bridge_reservation  --decl RectangularH3.ThirdG9.paired_bin_cyclic_clean
