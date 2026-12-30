#!/bin/bash
set -euo pipefail
REST=$(cd "$(dirname "$0")";pwd); R=$(cd "$REST/../..";pwd); W="$R/h3-dot-fb-lead"; I="$R/h3-dot-integration-verified"; V="$R/h3-dot-base-recovery/base/v"; C="$R/h3-dot-integration-candidates"
F="$I/selected-finite-core-2039-v1"; A="$I/selected-DP29-stage-A2039-v1"; B="$I/selected-DP29-stage-B2039-v1"; D="$I/selected-DP29-stage-C2039-v1"; H="$I/strong49-selected-2039-v1"; J="$I/selected-flexible-v4-2039-v2"; Q="$R/h3-dot-fa-window/qr-flexible-rows-selected2039-v5"; N="$R/h3-dot-fa-window/qr-flexible-numeric-weak2039-v6"
(cd "$J";sha256sum -c FLEXIBLE-V4-SELECTED-ACCEPTED.sha256 >/dev/null)
(cd "$Q";sha256sum -c QR-OWNED-CORE-V5-ACCEPTED.sha256 >/dev/null;sha256sum -c QROriginalOwnedCoreV5_2039.checksums >/dev/null;sha256sum -c QROriginalOwnedCoreV5_2039Type.checksums >/dev/null)
(cd "$N";sha256sum -c QR-NUMERICAL-CORE-V6-ACCEPTED.sha256 >/dev/null;sha256sum -c QROriginalNumericalCoreV6_2039.checksums >/dev/null;sha256sum -c QROriginalNumericalCoreV6_2039Type.checksums >/dev/null)
QT="$R/h3-dot-fa-window/qr-local-template-2039-v2"; QS="$R/h3-dot-fa-window/qr-shared-reindex-2039-v1"; QG="$R/h3-dot-fa-window/qr-group-generic-2039-v5"; QH="$R/h3-dot-fa-window/qr-group-generic-2039-v7"
(cd "$QT";sha256sum -c QRLocalOriginalTemplate2039.ACCEPTED.sha256 >/dev/null;sha256sum -c QRLocalOriginalTemplate2039.checksums >/dev/null)
(cd "$QS";sha256sum -c FBV4SubfamilyIntoFullLocal.checksums >/dev/null;sha256sum -c FBV4SubfamilyIntoFullLocalType.checksums >/dev/null)
(cd "$QG";sha256sum -c QRGroupedRowEliminationV3_2039.ACCEPTED.sha256 >/dev/null)
(cd "$QH";for m in QRGroupedTargetSampleV4_2039 QRGroupedTargetCommonV4_2039;do sha256sum -c "$m.ACCEPTED.sha256" >/dev/null;done)
exec 9>"$R/h3-dot-lean.lock";flock -w 120 9
mem=$(awk '/MemAvailable/{print $2}' /proc/meminfo); free=$(df -Pk "$W"|awk 'NR==2{print $4}');echo "mem=$mem disk=$free"; [[ "$mem" -ge 6500000 && "$free" -ge 1677722 ]]
cd "$V";source env65.sh
export LEAN_PATH="$REST:$W:$QT:$QS:$QG:$QH:$N:$Q:$J:$H:$D:$B:$A:$F:$R/h3-dot-base-recovery/base/old/math-full:$ROOT65/check65/local-objects:$LEAN_PATH" MIMALLOC_PURGE_DELAY=0
cd "$REST";ulimit -s 262144
opts=(--load-dynlib="$ROOT65/runtime/n.so" -j1 -M4000 -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000 -DmaxHeartbeats=6000000)
M=RestoreKey14Actual2039
[[ ! -e "$M.strict.log" && ! -e "$M.kernel.log" ]]
lean --deps "$M.lean" > "$M.deps.log" 2>&1
python3 "$C/run_monitored.py" 60 lean "${opts[@]}" -o "$M.olean" "$M.lean" > "$M.strict.log" 2>&1
python3 "$C/run_monitored.py" 60 leanchecker -v "$M" > "$M.kernel.log" 2>&1
grep -Fx "replaying $M" "$M.kernel.log"
sha256sum "$M.lean" "$M.olean" "$M.deps.log" "$M.strict.log" "$M.kernel.log" RESTORED-OBJECTS.tsv > "$M.checksums"
cat "$M.strict.log" "$M.kernel.log"
