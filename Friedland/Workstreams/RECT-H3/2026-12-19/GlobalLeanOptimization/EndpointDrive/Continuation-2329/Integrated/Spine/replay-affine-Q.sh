#!/usr/bin/env bash
set -euo pipefail
B=$1; S=$B/h3-spine-2247; R=$B/h3-durable-restart
export LEAN_PATH="$S/obj:${LEAN_PATH:-}"
for m in SharedSpineSchubertScalarReserveFixedChart SharedSpineSchubertNormalAffineMatrix; do
 args=();while IFS= read -r n; do args+=(--decl "RectangularH3.SharedSpine.$n");done < <(sed -n 's/^#print axioms //p' "$S/$m.lean")
 d=SharedSpineSchubertScalarReserveChart
 [[ $m != SharedSpineSchubertNormalAffineMatrix ]] || d=SharedSpineSchubertScalarReserveFixedChart
 lake env python3 "$R/replay_unit.py" --project "$PWD" --source "$S/$m.lean" --objects "$S/obj" --store "$R/sealed" --lock "$B/h3-recovery-tools/lean.lock" --recipe "$S/replay-affine-Q.sh" --position SharedSpine:explicit-full-normal-affine-Q-nonzero --input "$S/obj/$d.olean" "${args[@]}"
done
