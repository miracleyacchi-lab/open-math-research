#!/usr/bin/env bash
set -euo pipefail
for m in BandActualFront BandPhysicalWindows BandRowOperations; do
 if grep -qs 'exit=0$' "/tmp/h3-conn/logs/$m.strict" &&
    grep -qs 'exit=0$' "/tmp/h3-conn/logs/$m.kernel" &&
    [[ "/tmp/h3-conn/logs/$m.kernel" -nt "/tmp/h3-conn/src/$m.lean" ]]; then continue; fi
 bash h3-implementation-first/endpoint-followup/replay-band-stages.sh "$m"
done
