#!/usr/bin/env bash
set -euo pipefail
a=/tmp/h3-conn
for m in BandExactKernelStep BandPivotKernelBasis SharedSpineCharge HigherSqrtReserve H3DivisibleClipped BandEndpointInput $(printf 'BandEndpointInputs%02d ' {0..19}); do
  if [[ -f "$a/obj/$m.olean" && -f "$a/logs/$m.kernel" && "$a/logs/$m.kernel" -nt "$a/src/$m.lean" ]] && grep -q 'exit=0$' "$a/logs/$m.strict" && grep -q 'exit=0$' "$a/logs/$m.kernel"; then continue; fi
  bash /tmp/replay-g29-607.sh "$m" || { code=$?; printf '%s currently blocked: %s\n' "$m" "$code"; if [[ "$m" == BandEndpointInput || "$code" == 51 ]]; then exit "$code"; fi; }
done
