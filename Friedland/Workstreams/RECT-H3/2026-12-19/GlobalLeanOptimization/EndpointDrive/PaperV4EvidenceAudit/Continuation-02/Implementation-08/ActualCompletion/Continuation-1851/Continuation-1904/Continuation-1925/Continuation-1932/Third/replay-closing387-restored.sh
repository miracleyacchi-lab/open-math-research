#!/usr/bin/env bash
set -euo pipefail
B=$1; W=$B/h3-third-legacy-exact; R=$B/h3-durable-restart; C=$B/h3-third-geometry-rehydrate
export LEAN_PATH="$W/obj:$C/obj:$R/obj:$B/h3-recovery-publish/ThirdGap:$B/h3-g29-rehydrate/obj:$B/h3-band-rehydrate/obj:$LEAN_PATH"
for m in ThirdFiniteAllocationGridLatestRestoredNext ThirdNegativeFourNext; do
  end=$((SECONDS+900))
  until [ -s "$W/obj/$m.olean" ]; do
    if [ "$SECONDS" -ge "$end" ]; then echo "missing object: $m"; exit 2; fi
    sleep 5
  done
done
ns=RectangularH3.EarlyTransport46
python3 "$R/replay_unit.py" --project "$PWD" --source "$W/src/ThirdHistoricalNegative387RestoredClosed.lean" --objects "$W/obj" --store "$R/sealed" --lock "$B/h3-recovery-tools/lean.lock" --recipe "$W/replay-closing387-restored.sh" --position ThirdGap:historical387-final --input "$W/obj/ThirdFiniteAllocationGridLatestRestoredNext.olean" --input "$W/obj/ThirdNegativeFourNext.olean" --input "$C/obj/ThirdHistoricalNegative387Next.olean" --decl "$ns.historical_old_keys_perm" --decl "$ns.historical_negative_387_closed"
