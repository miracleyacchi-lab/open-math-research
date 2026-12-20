#!/usr/bin/env bash
set -euo pipefail
B=$1; W=$B/h3-g9-third-exact; R=$B/h3-durable-restart; T=$B/h3-third-legacy-exact
export LEAN_PATH="$W/obj:$B/h3-sixone-eta-overlay/obj:$T/wide-analytic-obj:$T/archive-binary-obj:$T/obj:$B/h3-third-geometry-rehydrate/obj:$R/obj:$B/h3-recovery-publish/ThirdGap:$B/h3-g29-rehydrate/obj:$B/h3-band-rehydrate/obj:${LEAN_PATH:-}"
while IFS= read -r m; do
  ns=RectangularH3.EarlyTransport46
  if [[ $m == Official* ]];then ns=RectangularH3.Backwards107;fi
  args=(); while IFS= read -r n;do args+=(--decl "$ns.$n");done < <(sed -n 's/^#print axioms //p' "$W/src/$m.lean")
  # Avoid holding the shared guard across multiple receipt modules.
  lake env python3 "$R/replay_unit.py" --project "$PWD" --source "$W/src/$m.lean" --objects "$W/obj" --store "$R/sealed" --lock "$B/h3-recovery-tools/lean.lock" --recipe "$W/replay-wing-g9.sh" --position ThirdGap:archive-wing-new-pure-witnesses "${args[@]}"
done < "$W/g9-ready.order"
