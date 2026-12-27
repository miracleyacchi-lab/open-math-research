#!/usr/bin/env bash
set -euo pipefail;: "${H3_LEAN_BIN:?}" "${H3_LEAN_LOCK:?}" "${H3_ROOT_LEAN_PATH:?}"
cd "$(dirname "$0")";export PATH="$H3_LEAN_BIN:$PATH" LEAN_PATH="$PWD:$H3_ROOT_LEAN_PATH";sha256sum -c --quiet SHA256SUMS;lean --version|grep -F 4.33.1
exec 8>>"$H3_LEAN_LOCK";flock 8;while [ "$(awk '/^MemAvailable:/{print $2}' /proc/meminfo)" -lt 7500000 ];do sleep 2;done
if test "${SOURCE:-0}" = 1;then
 mkdir fresh-source;cp *.lean stages.txt fresh-source/;cd fresh-source;export LEAN_PATH="$PWD:$H3_ROOT_LEAN_PATH";while read -r m;do lean -j1 -M6000 -DwarningAsError=true -o "$m.olean" "$m.lean";done <stages.txt
fi
lean -j1 -M6000 -DwarningAsError=true AuditTrueLongLow192Dec27.lean >cold-grid-type.log
lean -j1 -M6000 -DwarningAsError=true AuditOriginalSameFrameAllPhysicalZAtWidth100Dec27.lean >cold-Z-type.log
leanchecker -v U5ActualTwoOwnerAndTrueSplitGridForEveryLongLowWidth192Dec27 >cold-grid-kernel.log
leanchecker -v U5RealSingleFourDonorFrameAndAllPhysicalZForEntireInitialWidth100Dec27 >cold-Z-kernel.log
echo COLD_OK
