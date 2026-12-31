#!/bin/bash
# Exact conditional row154 bridge once, with already accepted provider roots.
set -euo pipefail
R=${H3_RESTORE_WORKSPACE:-$(cd "$(dirname "$0")/.." && pwd)}
I=$R/h3-dot-integration-verified
V=$R/h3-dot-base-recovery/base/v
C=$R/h3-dot-integration-candidates
FB=$R/h3-dot-fb-lead
W=$FB
S=$C/row154-sole-pair9-assembly-source2039
[[ $# -eq 1 && ! -e "$1" && ${H3_ROW154_ASSEMBLY_PARENT_APPROVAL:-} == yes ]] || exit 5
OUT=$1
test "$(sha256sum "$S/SOURCE-MANIFEST.sha256"|cut -d' ' -f1)" = 52b8b57a412b6b12df8f6d0a97524718a61d9c5813e446d51a2a9c671138086f
(cd "$S";sha256sum -c SOURCE-MANIFEST.sha256 >/dev/null)
(cd "$R";sha256sum -c "$S/EXACT-PROVIDERS.sha256" >/dev/null)
R10=$I/row154-pair10-structural-v4-2039-v1
R11=$I/row154-pair11-structural-v4-2039-v1
RSM=$I/row154-sm27source-v2-2039-v1
RCT=$I/row154-coordinate-target-2039-v1
for dir in "$R10" "$R11" "$RSM" "$RCT";do
 (cd "$dir"; for f in *.ACCEPTED.sha256; do sha256sum -c "$f" >/dev/null;done)
done
(cd "$FB";sha256sum -c FBV4SameMarkedStructural8V3_2039.checksums FBV4SameMarkedStructural8V3_2039Type.checksums >/dev/null)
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
exec 9>"$R/h3-dot-lean.lock";flock -n 9 || { echo 'Lock unavailable; no attempt';exit 5; }
mem=$(awk '/^MemAvailable:/{print $2}' /proc/meminfo)
avail=$(df --output=avail -B1 "$R"|tail -1|tr -d ' ')
[[ $mem -ge 7500000 && $avail -ge 1717986919 ]] || { echo "Resource gate mem=$mem disk=$avail";exit 5; }
cap=4500
limit=1
mkdir "$OUT";W=$(cd "$OUT" && pwd)
mods=(FBV4QR154GridPaidOfPair9_2039)
counts=(3)
for n in "${mods[@]}";do cp "$S/$n.lean" "$S/${n}Type.lean" "$W/";done
cp "$S/SOURCE-MANIFEST.sha256" "$W/"
printf 'mem_available_kib=%s
lean_cap_mib=%s
disk_available_bytes=%s
max_modules=%s
prior_modules_replayed=0
physical_rank_test=none
' "$mem" "$cap" "$avail" "$limit" > "$W/resource-gate.txt"
cd "$R/h3-dot-base-recovery/base/v";source env65.sh
export LEAN_PATH="$W:$FB:$R10:$R11:$RSM:$RCT:$PAIR5FINAL:$PAIR5AUG:$PAIR5PROJ:$PAIR5ACT:$PAIR5LIT:$PAIR5DS:$PAIR5VAR:$PAIR5PART:$PAIR6:$FIN1:$CORR:$COORD:$AMB:$SOL:$GEN:$FN:$FC:$GC:$GS:$PM:$PZ:$RANK:$PD:$DUAL:$POLY:$EQ:$AUX:$BASE:$PP:$PO:$WG:$XC:$EP:$PURE:$BR:$FD:$SY:$VG:$PT:$V4:$S985:$HS49:$QL49:$C10:$C8:$QB:$QT:$QS:$QG:$QH:$N:$Q:$J:$H:$D:$B:$A:$F:$R/h3-dot-base-recovery/base/old/math-full:$ROOT65/check65/local-objects:$LEAN_PATH" MIMALLOC_PURGE_DELAY=0
cd "$W";ulimit -s 262144
opts=(--load-dynlib="$ROOT65/runtime/n.so" -j1 -M"$cap" -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000 -DmaxHeartbeats=6000000)
for ((j=0;j<limit;j++));do
 n=${mods[$j]};cnt=${counts[$j]}
 set +e
 python3 "$C/run_monitored.py" 65 lean "${opts[@]}" -o "$n.olean" "$n.lean" > "$n.strict.log" 2>&1
 strict=$?;kernel=not_run;audit=not_run;kaudit=not_run
 if [[ $strict == 0 ]];then python3 "$C/run_monitored.py" 65 leanchecker -v "$n" > "$n.kernel.log" 2>&1;kernel=$?;fi
 if [[ $kernel == 0 ]];then python3 "$C/run_monitored.py" 65 lean "${opts[@]}" -o "${n}Type.olean" "${n}Type.lean" > "$n.type.log" 2>&1;audit=$?;fi
 if [[ $audit == 0 ]];then python3 "$C/run_monitored.py" 65 leanchecker -v "${n}Type" > "$n.type.kernel.log" 2>&1;kaudit=$?;fi
 set -e
 printf 'strict_exit=%s\nK_exit=%s\nimport_audit_exit=%s\nimport_audit_K_exit=%s\n' "$strict" "$kernel" "$audit" "$kaudit" > "$n.status.txt"
 cat "$n.status.txt";tail -15 "$n.strict.log"
 if [[ $strict != 0 || $kernel != 0 || $audit != 0 || $kaudit != 0 ]];then
    sha256sum "$n".* "${n}Type".* > "$n.FAILED.sha256";exit 6
 fi
 grep -Fx "replaying $n" "$n.kernel.log"
 grep -Fx "replaying ${n}Type" "$n.type.kernel.log"
 N="$n" CNT="$cnt" python3 - <<'PY'
import re,os
for suf in ('strict.log','type.log'):
 s=open(os.environ['N']+'.'+suf).read()
 rows=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',s);none=s.count('does not depend on any axioms')
 assert len(rows)+none==int(os.environ['CNT']),(suf,len(rows)+none)
 for row in rows:
  names={re.sub(r'\.\{[^}]*\}$','',x.strip()) for x in row.split(',') if x.strip()}
  assert not names-{'propext','Classical.choice','Quot.sound'},names
 print(os.environ['N'],suf,'AXIOMS PASS',len(rows)+none)
PY
 sha256sum "$n".* "${n}Type".* > "$n.ACCEPTED.sha256"
done
sha256sum *.ACCEPTED.sha256 resource-gate.txt SOURCE-MANIFEST.sha256 > ROW154-ASSEMBLY-PAIR9-ONLY-ACCEPTED.sha256
