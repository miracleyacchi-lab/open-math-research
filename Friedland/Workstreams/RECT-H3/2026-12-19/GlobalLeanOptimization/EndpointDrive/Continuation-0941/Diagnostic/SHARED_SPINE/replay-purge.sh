#!/usr/bin/env bash
set -euo pipefail
B=$(realpath "${1:?workspace root}")
W=$(cd "$(dirname "$0")" && pwd)
AUX="${2:?directory with accepted min modulus Valid}"
LOW="${3:?accepted low-case object overlay}"
FIRST="${4:?A17 first accepted overlay}"
SECOND="${5:?A17 second accepted overlay}"
T=$B/h3-third-legacy-exact
R=$B/h3-durable-restart
P=$B/h3-g9-third-exact
export PATH="$B/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
export MIMALLOC_PURGE_DELAY=0
export LEAN_PATH="$LOW:$FIRST:$SECOND:$AUX:$B/h3-complex-instance-native/obj:$B/h3-spine-2247/obj:$B/h3-shared-spine-arithmetic/obj:$B/h3-centered-width-recovery/reduced-rank-budget-I/obj:/tmp/centered-width-recovery/obj:$B/h3-centered-next25/obj:$B/h3-centered-next42/obj:$B/h3-centered-next74/obj:$P/obj:$B/h3-sixone-eta-overlay/obj:$T/wide-analytic-obj:$T/archive-binary-obj:$T/obj:$B/h3-third-geometry-rehydrate/obj:$R/obj:$B/h3-recovery-publish/ThirdGap:$B/h3-g29-rehydrate/obj:$B/h3-band-rehydrate/obj"
m=OfficialAfterA17LowAndCase3aHigh0941
cd "$B/h3-restored-v4"
python3 "$P/run-process-metrics.py" lake env python3 "$R/replay_unit.py" \
  --project "$PWD" --source "$W/$m.lean" --objects "$W/obj" --store "$W/sealed" --lock "$B/h3-recovery-tools/lean.lock" \
  --recipe "$W/replay-purge.sh" --timeout 65 --position Case3a:Official:A17AndLow:0941:ImmediatePurge \
  --input "$LOW/OfficialAfterA17SecondAndCase3aLowInteger0925.olean" --input "$AUX/Case3aValidMinimum0925.olean" \
  --decl RectangularH3.Backwards107.official_after_a17_low_and_case3a_high_0941
