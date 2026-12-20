#!/bin/bash
set -euo pipefail
B=$(cd "$(dirname "$0")/.." && pwd)
S=$B/h3-spine-2247; O=$B/h3-complex-instance-native; R=$B/h3-durable-restart
export PATH=$B/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH LEAN_PATH="$O/obj:$S/obj:$B/h3-shared-spine-arithmetic/obj:$B/h3-centered-width-recovery/reduced-rank-budget-I/obj:$B/h3-band-rehydrate/obj"
cd "$B/h3-restored-v4"
lake env python3 "$R/replay_unit.py" --project "$PWD" --source "$O/SharedSpineCase3aComplexInstance.lean" --objects "$O/obj" --store "$R/sealed" --lock "$B/h3-recovery-tools/lean.lock" --recipe "$O/replay-entrance.sh" --position SharedSpine:standard-complex-literal-Q --decl RectangularH3.SharedSpine.Literal.actual_case3a_halfwidth_raw_schubert_reference_complex
