#!/usr/bin/env bash
set -euo pipefail
B=$(realpath "${1:?workspace root}")
A=$(realpath "${2:?accepted exact 1031 root and overlays record}")
D=$(cd "$(dirname "$0")" && pwd)
m=OfficialHighAfterA17FifthD9Transferred1104
old=OfficialAfterThirdWingA17FifthD9Transferred1031
R=$B/h3-durable-restart
W=$B/h3-g9-third-exact
(cd "$A"; sha256sum -c --quiet "$old.accepted" EXACT-SHADOW-PINS A17-INPUT-PINS D9-COMPATIBLE-INPUT-PINS)
python3 "$D/audit-active-order.py" "$B" "$A" "$D" | tee "$D/ACTIVE-PINS.tsv"
export PATH="$B/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
IFS= read -r exact <"$D/ACTIVE-LEAN-PATH"
export LEAN_PATH="$D/obj:$exact"
cd "$B/h3-restored-v4"
python3 "$W/run-process-metrics.py" lake env python3 "$R/replay_unit.py" \
  --project "$PWD" --source "$D/$m.lean" --objects "$D/obj" --store "$D/sealed" --lock "$B/h3-recovery-tools/lean.lock" \
  --recipe "$D/replay-latest.sh" --timeout 45 --position Case3a:Official:AfterA17FifthD9:1104 \
  --input "$A/$old.olean" --input "$B/h3-case3a-0925.v4sntP/obj/Case3aValidMinimum0925.olean" \
  --decl RectangularH3.Backwards107.official_high_after_a17_fifth_d9_transferred_1104
