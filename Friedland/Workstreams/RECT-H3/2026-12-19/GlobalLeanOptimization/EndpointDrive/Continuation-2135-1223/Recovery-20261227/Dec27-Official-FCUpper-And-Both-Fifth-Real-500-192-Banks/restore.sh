#!/usr/bin/env bash
set -eu -o pipefail
: "${H3_LEAN_BIN:?}" "${H3_LEAN_LOCK:?}" "${H3_ROOT_LEAN_PATH:?See README.ja.txt}"
cd "$(dirname "$0")";p="$PWD";m=ActualH3AfterFiniteUpperAndFifthEntireMiddle500EntireLow192AndAllActualFourAndPairBanksDec27
sha256sum --strict --quiet -c SHA256SUMS;export PATH="$H3_LEAN_BIN:$PATH";lean --version|grep '4.33.1'
mkdir regenerated; cd regenerated;cp "$p/$m.lean" "$p/AuditBothTrueFifthEndsOnAdoptedFCUpperDec27.lean" .
export LEAN_PATH="$PWD:$p:$p/official-parent:$H3_ROOT_LEAN_PATH"
exec 8>>"$H3_LEAN_LOCK";flock 8;while [ "$(awk '/^MemAvailable:/{print $2}' /proc/meminfo)" -lt 7500000 ];do sleep 2;done
run(){ local n="$1";shift;python3 "$p/replay/timestamp_run.py" "$n.time" "$@" > "$n.log" 2>&1; }
run strict lean -j1 -M6000 -DwarningAsError=true -o "$m.olean" "$m.lean";cmp "$m.olean" "$p/$m.olean"
run type lean -j1 -M6000 -DwarningAsError=true AuditBothTrueFifthEndsOnAdoptedFCUpperDec27.lean
run K leanchecker -v "$m";sha256sum "$m.olean";cat strict.time type.time K.time;echo COLD_COMPLETE_BOTH_TRUE_FIFTH_PORTS
