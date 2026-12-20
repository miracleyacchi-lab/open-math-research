#!/usr/bin/env bash
set -euo pipefail
for m in ThirdReducedSingleCentre ThirdReducedDivisor28; do
 if grep -qs 'exit=0$' "/tmp/h3-conn/logs/$m.strict" &&
    grep -qs 'exit=0$' "/tmp/h3-conn/logs/$m.kernel" &&
    [[ "/tmp/h3-conn/logs/$m.kernel" -nt "/tmp/h3-conn/src/$m.lean" ]]; then continue; fi
 bash /tmp/replay-g29-607.sh "$m" || { n=$?; if [[ $n = 51 ]]; then exit 51; fi; }
done
