#!/usr/bin/env bash
set -euo pipefail
d="$(dirname "$0")"
for m in BandEndpointInput BandRawCoordinates BandPivotKernelBasis SharedSpineCharge BandConormalTransport BandLiteralConormal; do
 if grep -qs 'exit=0$' "/tmp/h3-conn/logs/$m.strict" &&
    grep -qs 'exit=0$' "/tmp/h3-conn/logs/$m.kernel" &&
    [[ "/tmp/h3-conn/logs/$m.kernel" -nt "/tmp/h3-conn/src/$m.lean" ]]; then continue; fi
 bash "$d/replay-band-stages.sh" "$m" || { code=$?; if [[ $code == 51 ]]; then exit "$code"; fi; }
done
