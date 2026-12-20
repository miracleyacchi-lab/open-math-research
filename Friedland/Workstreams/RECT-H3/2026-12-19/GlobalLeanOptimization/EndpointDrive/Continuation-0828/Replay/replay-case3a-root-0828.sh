#!/usr/bin/env bash
set -euo pipefail
B=$(realpath "${1:?workspace root}")
W=$B/h3-g9-third-exact; T=$B/h3-third-legacy-exact; R=$B/h3-durable-restart
S=$B/h3-spine-2247; C=$B/h3-complex-instance-native
for deps in "$S/obj/SharedSpineCase3aFinalActual.olean" "$C/obj/Mathlib/Analysis/Complex/Polynomial/Basic.olean"; do
  if [[ ! -s "$deps" ]]; then echo "Required pinned object missing: ${deps##*/}" >&2; exit 75; fi
done
export PATH="$B/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
export LEAN_PATH="$C/obj:$S/obj:$B/h3-shared-spine-arithmetic/obj:$B/h3-centered-width-recovery/reduced-rank-budget-I/obj:/tmp/centered-width-recovery/obj:$B/h3-centered-next25/obj:$B/h3-centered-next42/obj:$B/h3-centered-next74/obj:$W/obj:$B/h3-sixone-eta-overlay/obj:$T/wide-analytic-obj:$T/archive-binary-obj:$T/obj:$B/h3-third-geometry-rehydrate/obj:$R/obj:$B/h3-recovery-publish/ThirdGap:$B/h3-g29-rehydrate/obj:$B/h3-band-rehydrate/obj:${LEAN_PATH:-}"
cd "$B/h3-restored-v4"
m=OfficialAfterCase3a0828
lake env python3 "$R/replay_unit.py" --project "$PWD" --source "$W/src/$m.lean" --objects "$W/obj" --store "$R/sealed" --lock "$B/h3-recovery-tools/lean.lock" --recipe "$W/replay-case3a-root-0828.sh" --position Official:Case3a:standard-complex \
  --input "$S/obj/SharedSpineCase3aFinalActual.olean" --input "$C/obj/Mathlib/Analysis/Complex/Polynomial/Basic.olean" \
  --input "$W/obj/OfficialAfterThirdWingA16Fifth0828.olean" --decl RectangularH3.Backwards107.valid_shared_spine_case3a_0828 \
  --decl RectangularH3.Backwards107.official_after_shared_spine_case3a_ends_0828
