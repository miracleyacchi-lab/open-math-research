#!/usr/bin/env bash
set -euo pipefail
B=$1; C=$B/h3-third-geometry-rehydrate; R=$B/h3-durable-restart
export LEAN_PATH="$C/obj:$R/obj:$B/h3-recovery-publish/ThirdGap:$B/h3-g29-rehydrate/obj:$B/h3-band-rehydrate/obj:$LEAN_PATH"
export PATH="$B/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
python3 "$R/replay_unit.py" --project "$PWD" --source "$R/ThirdGap160/ThirdFiniteAllocationGridResidualNext.lean" --objects "$C/obj" --store "$R/sealed" --lock "$B/h3-recovery-tools/lean.lock" --recipe "$R/ThirdGap160/replay-residual-endpoint.sh" --position "ThirdGap:actual-historical-negative-160" --decl RectangularH3.EarlyTransport46.thirdResidualArchiveKeys_next --decl RectangularH3.EarlyTransport46.thirdResidualArchive_grid_next
