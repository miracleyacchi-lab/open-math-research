#!/usr/bin/env bash
set -euo pipefail
B=$(realpath "${1:?workspace root}")
W=$B/h3-g9-third-exact
T=$B/h3-third-legacy-exact
R=$B/h3-durable-restart
export PATH="$B/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
export LEAN_PATH="$B/h3-complex-instance-native/obj:$B/h3-spine-2247/obj:$B/h3-shared-spine-arithmetic/obj:$B/h3-centered-width-recovery/reduced-rank-budget-I/obj:/tmp/centered-width-recovery/obj:$B/h3-centered-next25/obj:$B/h3-centered-next42/obj:$B/h3-centered-next74/obj:$W/obj:$B/h3-sixone-eta-overlay/obj:$T/wide-analytic-obj:$T/archive-binary-obj:$T/obj:$B/h3-third-geometry-rehydrate/obj:$R/obj:$B/h3-recovery-publish/ThirdGap:$B/h3-g29-rehydrate/obj:$B/h3-band-rehydrate/obj:${LEAN_PATH:-}"
cd "$B/h3-restored-v4"
for m in "$@"; do
  if [[ "$m" == "$B" ]]; then continue; fi
  src="$W/src/$m.lean"
  args=()
  while IFS= read -r d; do args+=(--decl "RectangularH3.Backwards107.$d"); done < <(awk '/^#print axioms/{print $3}' "$src")
  while IFS= read -r dep; do
    for obj in "$W/obj" "$B/h3-spine-2247/obj" "$B/h3-band-rehydrate/obj" "$B/h3-complex-instance-native/obj"; do
      file="$obj/${dep//.//}.olean"
      if [[ -s "$file" ]]; then args+=(--input "$file"); break; fi
    done
  done < <(awk '/^import /{print $2}' "$src")
  python3 "$W/run-process-metrics.py" lake env python3 "$R/replay_unit.py" --project "$PWD" --source "$src" --objects "$W/obj" --store "$R/sealed" --lock "$B/h3-recovery-tools/lean.lock" --recipe "$W/replay-case3a-split-0848.sh" --position Official:Case3a:split "${args[@]}"
done
