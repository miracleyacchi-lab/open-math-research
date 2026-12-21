#!/usr/bin/env bash
set -euo pipefail
B=$(realpath "${1:?workspace}")
D=$(cd "$(dirname "$0")" && pwd)
A=/tmp/h3-case3a-d7-official-1104-MiZuhZ
M=Case3aHighD7Frontier1139
(cd "$A"; sha256sum -c --quiet OfficialAfterA17FifthD9AndD71104.accepted EXACT-ROOT-INPUT-PINS)
export PATH="$B/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
IFS= read -r path <"$A/ACTIVE-LEAN-PATH"
export LEAN_PATH="$D/obj:$path"
if ! flock -n "$B/h3-recovery-tools/lean.lock" -c true; then echo "guard busy; no run"; exit 75; fi
cd "$B/h3-restored-v4"
timeout 85 python3 "$B/h3-g9-third-exact/run-process-metrics.py" lake env python3 "$B/h3-durable-restart/replay_unit.py" \
 --project "$PWD" --source "$D/$M.lean" --objects "$D/obj" --store "$D/sealed" \
 --lock "$B/h3-recovery-tools/lean.lock" --recipe "$D/replay.sh" --timeout 60 --position Case3a:D7HighFrontier:1139 \
 --input "$A/OfficialAfterA17FifthD9AndD71104.olean" \
 --decl RectangularH3.Backwards107.case3a_high_width_min_1139 \
 --decl RectangularH3.Backwards107.case3a_high_13_42_window_1139 \
 --decl RectangularH3.Backwards107.case3a_d10_406_live_after_d7_1139 \
 --decl RectangularH3.Backwards107.case3a_d10_no_disjoint_row_budget_1139
