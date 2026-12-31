#!/bin/bash
set -euo pipefail
W=$(cd "$(dirname "$0")";pwd); R=$(dirname "$W"); I="$R/h3-dot-integration-verified"; V="$R/h3-dot-base-recovery/base/v"; C="$R/h3-dot-integration-candidates"
F="$I/selected-finite-core-2039-v1"; A="$I/selected-DP29-stage-A2039-v1"; B="$I/selected-DP29-stage-B2039-v1"; D="$I/selected-DP29-stage-C2039-v1"; H="$I/strong49-selected-2039-v1"; J="$I/selected-flexible-v4-2039-v2"; Q="$R/h3-dot-fa-window/qr-flexible-rows-selected2039-v5"; N="$R/h3-dot-fa-window/qr-flexible-numeric-weak2039-v6"
(cd "$J";sha256sum -c FLEXIBLE-V4-SELECTED-ACCEPTED.sha256 >/dev/null)
(cd "$Q";sha256sum -c QR-OWNED-CORE-V5-ACCEPTED.sha256 >/dev/null;sha256sum -c QROriginalOwnedCoreV5_2039.checksums >/dev/null;sha256sum -c QROriginalOwnedCoreV5_2039Type.checksums >/dev/null)
(cd "$N";sha256sum -c QR-NUMERICAL-CORE-V6-ACCEPTED.sha256 >/dev/null;sha256sum -c QROriginalNumericalCoreV6_2039.checksums >/dev/null;sha256sum -c QROriginalNumericalCoreV6_2039Type.checksums >/dev/null)
QT="$R/h3-dot-fa-window/qr-local-template-2039-v2"; QS="$R/h3-dot-fa-window/qr-shared-reindex-2039-v1"; QG="$R/h3-dot-fa-window/qr-group-generic-2039-v5"; QH="$R/h3-dot-fa-window/qr-group-generic-2039-v7"
(cd "$QT";sha256sum -c QRLocalOriginalTemplate2039.ACCEPTED.sha256 >/dev/null;sha256sum -c QRLocalOriginalTemplate2039.checksums >/dev/null)
(cd "$QS";sha256sum -c FBV4SubfamilyIntoFullLocal.checksums >/dev/null;sha256sum -c FBV4SubfamilyIntoFullLocalType.checksums >/dev/null)
(cd "$QG";sha256sum -c QRGroupedRowEliminationV3_2039.ACCEPTED.sha256 >/dev/null)
(cd "$QH";for m in QRGroupedTargetSampleV4_2039 QRGroupedTargetCommonV4_2039;do sha256sum -c "$m.ACCEPTED.sha256" >/dev/null;done)
QB="$R/h3-dot-fa-window/qr-local-template-2039-v3"
(cd "$QB";sha256sum -c QRLocalPairBasicReadsV3_2039.ACCEPTED.sha256 >/dev/null;sha256sum -c QRLocalPairBasicReadsV3_2039.checksums >/dev/null)
C8=$R/h3-dot-fa-window/qr-flexible-weak2039-v8
C10=$R/h3-dot-fa-window/qr-flexible-weak2039-v10
S985=$R/h3-dot-integration-verified/finite-scalar985-2039-v1
V4=$R/h3-dot-integration-verified/finite-v4-three-scalar-2039-v1
OC=$R/h3-dot-fa-window/qr-flexible-rows-selected2039-v5
PT=$R/h3-dot-integration-verified/qr-native-profile-transport-2039-v4
VG=$R/h3-dot-integration-verified/v4-actual-native-profile-geometry-2039-v1
PURE=$R/h3-dot-integration-verified/finite-postDP-enumeration-2039-v1
BR=$R/h3-dot-integration-verified/finite-postDP-enumeration-2039-v3
EP=$R/h3-dot-integration-verified/finite-postDP-executable-core-2039-v1
XC=$R/h3-dot-integration-verified/finite-postDP-executable-core-2039-v3
WG=$R/h3-dot-integration-verified/finite-postDP-width-grid-2039-v1
PO=$R/h3-dot-integration-verified/finite-postDP-grid-paid-or-2039-v1
SY=$R/h3-dot-integration-verified/selected-DP29-symbolic-2039-v1
FD=$R/h3-dot-integration-verified/finite-dispatch-2039-v1
PP="$R/h3-dot-integration-verified/v4-last-three-direct-paid-2039-v1"
(cd "$PP";sha256sum -c V4-LAST-THREE-DIRECT-PAID-ACCEPTED.sha256 >/dev/null)
(cd "$VG";sha256sum -c FiniteV4GeometryFromOrbit2039V5.ACCEPTED.sha256 >/dev/null)
HS49="$R/h3-dot-integration-verified/strong49-wrapper-v5-2039"
QL49="$R/h3-dot-fa-window/qr-low49-selected-2039-v4"
(cd "$HS49";sha256sum -c STRONG49-WRAPPER-V5-ACCEPTED.sha256 >/dev/null)
(cd "$QL49";sha256sum -c QRLow49-V4-ACCEPTED.sha256 >/dev/null)
CORR=$R/h3-dot-integration-verified/distinct-pair1-original-corr-v5-2039-v1
COORD=$R/h3-dot-integration-verified/distinct-pair1-original-coords-v5-2039-v1
AMB=$R/h3-dot-integration-verified/distinct-pair1-semanticambient-v5-2039-v1
SOL=$R/h3-dot-integration-verified/distinct-pair1-projectedsolution-v5-2039-v1
GEN=$R/h3-dot-integration-verified/distinct-projectedsolution-generic-2039-v1
FN=$R/h3-dot-integration-verified/distinct-pair1-freenormal-v4-2039-v1
FC=$R/h3-dot-integration-verified/distinct-pair1-freecoord-v4-2039-v1
GC=$R/h3-dot-integration-verified/distinct-pair1-groupcorr-v4-2039-v1
GS=$R/h3-dot-integration-verified/distinct-pair1-groupsum-v4-2039-v1
PM=$R/h3-dot-integration-verified/distinct-pair1-projected-matrix-v3-2039-v1
PZ=$R/h3-dot-integration-verified/distinct-pair1-projected-original-2039-v1
RANK=$R/h3-dot-integration-verified/distinct-pair1-polyrank-v3-2039-v1
PD=$R/h3-dot-integration-verified/distinct-pair1-polydual-resume-2039-v1
DUAL=$R/h3-dot-integration-verified/distinct-pair1-polydual-rank-2039-v1
POLY=$R/h3-dot-integration-verified/distinct-pair1-polysource-v4-2039-v1
EQ=$R/h3-dot-integration-verified/distinct-pair1-auxeq-v4-2039-v1
AUX=$R/h3-dot-integration-verified/distinct-pair1-aux-v2-2039-v1
BASE=$R/h3-dot-integration-verified/distinct-pair1-aux-first-2039-v1
FIN1="$R/h3-dot-integration-verified/distinct-pair1-original-final-v5-2039-v1"
(cd "$FIN1";sha256sum -c FBV4DistinctPair1OriginalFinalV5_2039.ACCEPTED.sha256 >/dev/null)

PAIR5FINAL="$R/h3-dot-integration-verified/row124-pair5-originalbridge-v8-2039-v1"
PAIR5AUG="$R/h3-dot-integration-verified/row124-pair5-augmentation-v5-2039-v1"
PAIR5PROJ="$R/h3-dot-integration-verified/row124-pair5-projectedphysical-v5-2039-v1"
PAIR5ACT="$R/h3-dot-integration-verified/row124-pair5-actualsource-v4-2039-v1"
PAIR5LIT="$R/h3-dot-integration-verified/row124-pair5-literalsolve-v2-2039-v1"
PAIR5DS="$R/h3-dot-integration-verified/row124-pair5-directsum-v3-2039-v1"
PAIR5VAR="$R/h3-dot-integration-verified/row124-pair5-variable-v5-2039-v1"
PAIR5PART="$R/h3-dot-integration-verified/row124-pair5-partitions-v3-2039-v1"
PAIR6="$R/h3-dot-integration-verified/row124-pair6-v8-2039-v1"
for dir in "$PAIR5FINAL" "$PAIR5AUG" "$PAIR5PROJ" "$PAIR5ACT" "$PAIR5LIT" "$PAIR5DS" "$PAIR5VAR" "$PAIR5PART" "$PAIR6";do
 (cd "$dir"; for f in *.ACCEPTED.sha256; do sha256sum -c "$f" >/dev/null; done)
done
(cd "$W";sha256sum -c FBV4QR124154GridPaid2039.checksums FBV4QR124154GridPaid2039Type.checksums FBV4Row125PaidTrim2039.checksums FBV4Row125PaidTrim2039Type.checksums >/dev/null)
exec 9>"$R/h3-dot-lean.lock";flock -n 9
mem=$(awk '/MemAvailable/{print $2}' /proc/meminfo); free=$(df -Pk "$W"|awk 'NR==2{print $4}');echo "mem=$mem disk=$free"; [[ "$mem" -ge 7500000 && "$free" -ge 1677722 ]]
cd "$V";source env65.sh
export LEAN_PATH="$W:$PAIR5FINAL:$PAIR5AUG:$PAIR5PROJ:$PAIR5ACT:$PAIR5LIT:$PAIR5DS:$PAIR5VAR:$PAIR5PART:$PAIR6:$FIN1:$CORR:$COORD:$AMB:$SOL:$GEN:$FN:$FC:$GC:$GS:$PM:$PZ:$RANK:$PD:$DUAL:$POLY:$EQ:$AUX:$BASE:$PP:$PO:$WG:$XC:$EP:$PURE:$BR:$FD:$SY:$VG:$PT:$V4:$S985:$HS49:$QL49:$C10:$C8:$QB:$QT:$QS:$QG:$QH:$N:$Q:$J:$H:$D:$B:$A:$F:$R/h3-dot-base-recovery/base/old/math-full:$ROOT65/check65/local-objects:$LEAN_PATH" MIMALLOC_PURGE_DELAY=0
cd "$W";ulimit -s 262144
opts=(--load-dynlib="$ROOT65/runtime/n.so" -j1 -M4500 -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000 -DmaxHeartbeats=6000000)
start=$SECONDS
for M in "$@";do
  while read -r mod;do
    if [[ -e "$W/$mod.lean" && ! -e "$W/$mod.olean" ]];then
      case "$mod" in FBV4SubfamilyIntoFullLocal) [[ -e "$QS/$mod.olean" ]] && cmp "$W/$mod.lean" "$QS/$mod.lean" || exit 8;;*) echo "missing checked local module $mod";exit 8;;esac
    fi
  done < <(sed -n 's/^import \([^ ]*\)$/\1/p' "$M.lean")
 for T in "$M" "${M}Type";do
  [[ ! -e "$T.strict.log" && ! -e "$T.kernel.log" ]] || { echo 'immutable log exists';exit 5; }
  (( SECONDS-start<80-6 )) || { echo 'bounded slot exhausted';exit 0;}
  n=$((80-(SECONDS-start))); ((n>34)) && n=34
  set +e
  python3 "$C/run_monitored.py" "$n" lean "${opts[@]}" -o "$T.olean" "$T.lean" >"$T.strict.log" 2>&1;a=$?;set -e;echo "exit=$a" >"$T.strict.exit";tail -35 "$T.strict.log"
  [[ "$a" == 0 ]] || exit "$a"
  ((SECONDS-start<80-5)) || { echo 'bounded slot exhausted before K (not accepted)';exit 0;}
  n=$((80-(SECONDS-start))); ((n>34)) && n=34
  set +e
  python3 "$C/run_monitored.py" "$n" leanchecker -v "$T" >"$T.kernel.log" 2>&1;b=$?;set -e;echo "exit=$b" >"$T.kernel.exit";cat "$T.kernel.log"
  [[ "$b" == 0 ]] || exit "$b"
  grep -Fx "replaying $T" "$T.kernel.log"
  sha256sum "$T.lean" "$T.olean" "$T.strict.log" "$T.strict.exit" "$T.kernel.log" "$T.kernel.exit" >"$T.checksums"
 done
 echo "COMPLETE $M"
done
