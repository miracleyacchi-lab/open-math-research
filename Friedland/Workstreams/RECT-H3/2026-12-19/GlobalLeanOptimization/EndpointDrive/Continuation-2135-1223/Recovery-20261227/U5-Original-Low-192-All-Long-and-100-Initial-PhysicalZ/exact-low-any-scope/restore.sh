#!/usr/bin/env bash
set -euo pipefail;: "${H3_LEAN_BIN:?}" "${H3_LEAN_LOCK:?}" "${H3_ROOT_LEAN_PATH:?Include actual bfaca584, 562 and v395 parents}";cd "$(dirname "$0")";export PATH="$H3_LEAN_BIN:$PATH" LEAN_PATH="$PWD:$H3_ROOT_LEAN_PATH";sha256sum --quiet -c SHA256SUMS;lean --version|grep 4.33.1
exec 8>>"$H3_LEAN_LOCK";flock 8;while [ "$(awk '/^MemAvailable:/{print $2}' /proc/meminfo)" -lt 7500000 ];do sleep 2;done
n=U5OriginalLowArmExactlyAfterEntireWidth192FromOffsetThirteenDec27
if [[ "${SOURCE:-0}" = 1 ]];then mkdir new;cp *.lean new;cd new;export LEAN_PATH="$PWD:$H3_ROOT_LEAN_PATH";lean -j1 -M6000 -DwarningAsError=true -o "$n.olean" "$n.lean";test "$(sha256sum "$n.olean"|cut -d' ' -f1)" = 645a8c740fb13e670e27811642cfb8aaba5405d60903704ac2e7d78e2f7e3545;fi
lean -j1 -M6000 -DwarningAsError=true AuditTrueLowRemainderAtAllScopesDec27.lean;leanchecker -v "$n";echo COLD_ACCEPTED
