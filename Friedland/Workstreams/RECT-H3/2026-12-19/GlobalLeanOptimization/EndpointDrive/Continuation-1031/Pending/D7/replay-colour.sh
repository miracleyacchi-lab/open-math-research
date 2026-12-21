#!/usr/bin/env bash
set -euo pipefail
B=$(realpath "${1:?workspace root}"); c=${2:?colour 0 through 7}; [[ "$c" =~ ^[0-7]$ ]]
D=$(cd "$(dirname "$0")" && pwd); m=Case3aD7Color${c}Cert1031
U=${3:-/tmp/h3-case3a-divisible-0925/obj}
T=$B/h3-third-legacy-exact; R=$B/h3-durable-restart; W=$B/h3-g9-third-exact
export PATH="$B/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
export LEAN_PATH="$D/obj:$U:$T/obj:$B/h3-band-rehydrate/obj:$R/obj:$W/obj:$B/h3-g29-rehydrate/obj"
cd "$B/h3-restored-v4"
python3 "$W/run-process-metrics.py" lake env python3 "$R/replay_unit.py" \
  --project "$PWD" --source "$D/$m.lean" --objects "$D/obj" --store "$R/sealed" --lock "$B/h3-recovery-tools/lean.lock" \
  --recipe "$D/replay-colour.sh" --timeout 45 --position "Case3a:D7Color${c}:1031" \
  --input "$D/obj/Case3aD7Chart1031.olean" --decl "RectangularH3.Case3aD7.scaled_injective${c}"
