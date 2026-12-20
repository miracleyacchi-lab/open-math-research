#!/bin/bash
set -e
B=$PWD; S=$B/h3-spine-2247; R=$B/h3-durable-restart
export PATH=$B/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH LEAN_PATH="$S/obj:$B/h3-shared-spine-arithmetic/obj:$B/h3-centered-width-recovery/reduced-rank-budget-I/obj:$B/h3-band-rehydrate/obj"
cd h3-restored-v4
for m in SharedSpineAllEigenRadialsFixed SharedSpineScalarAppendEigen SharedSpineActualScalarRosterCard SharedSpineHalfKLabelRoster SharedSpineActualFixedPShiftCounted SharedSpineActualCase3aHalfwidthQReference; do
 sh=$(sha256sum "$S/$m.lean"|cut -d' ' -f1)
 if [[ -s "$R/sealed/$m-$sh/receipt.json" && -f "$S/obj/$m.olean" ]]; then echo REUSE "$m"; continue; fi
 ns=$(sed -n 's/^namespace \(RectangularH3.SharedSpine.*\)/\1/p' "$S/$m.lean"|head -1)
 args=(); while read -r d; do args+=(--decl "$ns.$d"); done < <(sed -n 's/^#print axioms //p' "$S/$m.lean")
 lake env python3 "$R/replay_unit.py" --project "$PWD" --source "$S/$m.lean" --objects "$S/obj" --store "$R/sealed" --lock "$B/h3-recovery-tools/lean.lock" --recipe /tmp/replay-contact-q.sh --position SharedSpine:literal-Q "${args[@]}"
done
