#!/usr/bin/env bash
set -euo pipefail
B=$1; W=$B/h3-g9-third-exact; R=$B/h3-durable-restart
m=ThirdG9TaggedAllBins
lake env python3 "$R/replay_unit.py" --project "$PWD" --source "$W/src/$m.lean" --objects "$W/obj" --store "$R/sealed" --lock "$B/h3-recovery-tools/lean.lock" --recipe "$W/replay-all-tagged-bins.sh" --position G9:allocate-all-original-tagged-stars-across-bins --input "$W/obj/ThirdG9TaggedPairedBins.olean"  --decl RectangularH3.ThirdG9.cut_tagged_donor_blocks --decl RectangularH3.ThirdG9.allocate_all_tagged_bins
