#!/usr/bin/env bash
set -euo pipefail
: "${H3_LEAN_BIN:?}" "${H3_LEAN_LOCK:?}" "${H3_ROOT_LEAN_PATH:?}"
cd "$(dirname "$0")";export PATH="$H3_LEAN_BIN:$PATH" LEAN_PATH="$PWD:$PWD/upstream-original:$PWD/upstream-high:$H3_ROOT_LEAN_PATH"
sha256sum --check --quiet SHA256SUMS; lean --version|grep -F 4.33.1
exec 8>>"$H3_LEAN_LOCK";flock 8;while [ "$(awk '/^MemAvailable:/{print $2}' /proc/meminfo)" -lt 7500000 ];do sleep 2;done
m=ActualH3OriginalFirstSecondThirdBankFourthSixMarkAndFifthShort500Dec27
if test "${SOURCE:-0}" = 1;then
 mkdir cold-generated
 cp "$m.lean" AuditOfficialFourthAndFifth500Dec27.lean cold-generated/
 cd cold-generated; export LEAN_PATH="$PWD:$LEAN_PATH"
 python ../timestamp_run.py cold.strict.time lean -j1 -M6000 -DwarningAsError=true -o "$m.olean" "$m.lean" >cold.strict.log
 sha256sum "$m.olean";test "$(sha256sum "$m.olean"|cut -c1-64)" = "$(sha256sum "../$m.olean"|cut -c1-64)"
 tm=../timestamp_run.py
else
 tm=timestamp_run.py
fi
python "$tm" cold.type.time lean -j1 -M6000 -DwarningAsError=true AuditOfficialFourthAndFifth500Dec27.lean >cold.type.log
python "$tm" cold.K.time leanchecker -v "$m" >cold.K.log
echo COLD_OK
