#!/bin/bash
# PROVISIONAL source-only final QR assembly runner, requires actual B2 V27 and explicit parent slot. No literal roster data or shards.
set -euo pipefail
R=${H3_RESTORE_WORKSPACE:-$(cd "$(dirname "$0")/.." && pwd)}
P=$R/h3-dot-integration-candidates
F=$R/h3-dot-integration-verified/selected-finite-core-2039-v1
A=$R/h3-dot-integration-verified/selected-DP29-stage-A2039-v1
B=$R/h3-dot-integration-verified/selected-DP29-stage-B2039-v1
D=$R/h3-dot-integration-verified/selected-DP29-stage-C2039-v1
S=$R/h3-dot-integration-verified/strong49-selected-2039-v1
Q=$R/h3-dot-fa-window/qr-low49-selected-2039-v4
X=$R/h3-dot-integration-verified/qr-actual-positivity-overlap-2039-v3
H=$R/h3-dot-integration-verified/strong49-wrapper-v5-2039
C=$R/h3-dot-integration-verified/qr-native-signed49-2039-v2
AR=$R/h3-dot-integration-verified/qr-native-arithmetic-2039-v1
SIGNED=$R/h3-dot-integration-verified/qr-native-signed49-2039-v4
V24=$R/h3-dot-parent-restores/H3_V24_Direct1146
QR=$R/h3-dot-fa-window
RP=$R/h3-dot-integration-verified/qr-native-roster-pure-2039-v1
SCALAR=$R/h3-dot-integration-verified/qr-native-scalar-consumer-2039-v1
PURE=$R/h3-dot-integration-verified/finite-postDP-enumeration-2039-v1
BR=$R/h3-dot-integration-verified/finite-postDP-enumeration-2039-v3
EP=$R/h3-dot-integration-verified/finite-postDP-executable-core-2039-v1
XC=$R/h3-dot-integration-verified/finite-postDP-executable-core-2039-v3
WG=$R/h3-dot-integration-verified/finite-postDP-width-grid-2039-v1
SY=$R/h3-dot-integration-verified/selected-DP29-symbolic-2039-v1
FD=$R/h3-dot-integration-verified/finite-dispatch-2039-v1
RS=$P/qr-native-roster596-source2039
RT=$P/qr-native-roster596-type-audit-source2039
ARM=$R/h3-dot-integration-verified/qr-native-arm-cycle-2039-v1
RG=$R/h3-dot-integration-verified/qr-native-roster-guard-2039-v1
PROFILE=$R/h3-dot-integration-verified/qr-native-profile-transport-2039-v4
HOFF=$R/h3-dot-integration-verified/qr-actual-highoff-arm-2039-v1
OV=$R/h3-dot-integration-verified/qr-actual-variable-overlap-2039-v1
FLEX=$R/h3-dot-integration-verified/selected-flexible-v4-2039-v2
FB=$R/h3-dot-fb-lead
OWN=$QR/qr-flexible-rows-selected2039-v5
WEAK8=$QR/qr-flexible-weak2039-v8
WEAK10=$QR/qr-flexible-weak2039-v10
PIV=$QR/qr-native-lambda-fibre2039-v4
LAM=$QR/qr-native-lambda-fibre2039-v5
ANN=$QR/qr-native-joint-supply2039-v8
JOINT=$QR/qr-native-joint-supply2039-v10
ROW=$QR/qr-chart-row-pivot2039-v2
CORE=$QR/qr-dependent-chart2039-v7
CNT=$QR/qr-dependent-chart2039-v8
DEP=$QR/qr-dependent-chart2039-v9
GRAPH=$QR/qr-graph-coverage2039-v12
SEL=$QR/qr-graph-coverage2039-v14
COV=$QR/qr-graph-coverage2039-v15
B2DONE=$QR/qr-native-summed-b2-2039-v27
[[ $# -eq 1 && ! -e "$1" ]] || { echo 'need fresh workdir';exit 5; }
[[ ${H3_QR_FINAL_ASSEMBLY_PARENT_APPROVAL:-} == yes ]] || { echo 'need explicit parent slot approval';exit 5; }
W=$1
(cd "$F";sha256sum -c SELECTED-ACTUAL-FINITE-CORE.sha256 >/dev/null;grep -Fx 'strict_exit=0' selected-core.accepted-status.txt;grep -Fx 'K_exit=0' selected-core.accepted-status.txt)
for n in A B C;do
 dir=$R/h3-dot-integration-verified/selected-DP29-stage-${n}2039-v1
 (cd "$dir";sha256sum -c "DP-STAGE-$n-ACCEPTED.sha256" >/dev/null;grep -Fx 'strict_exit=0' stage.status.txt;grep -Fx 'K_exit=0' stage.status.txt;grep -Fx 'import_audit_exit=0' stage.status.txt;grep -Fx 'import_audit_K_exit=0' stage.status.txt)
done
(cd "$S";sha256sum -c STRONG49-SELECTED-ACCEPTED.sha256 >/dev/null;grep -Fx 'strict_exit=0' selected.status.txt;grep -Fx 'K_exit=0' selected.status.txt;grep -Fx 'import_audit_exit=0' selected.status.txt;grep -Fx 'import_audit_K_exit=0' selected.status.txt)
(cd "$Q";sha256sum -c QRLow49-V4-ACCEPTED.sha256 >/dev/null
 for checksum in QRLiveLoss49AtActualPeakV4_2039.checksums QRLoss49FromOriginalMxV4_2039.checksums QRLow49Types2039.checksums;do
    sha256sum -c "$checksum" >/dev/null
 done
 for e in *.strict.exit *.kernel.exit type.exit type.kernel.exit;do grep -Fx 'exit=0' "$e";done)
(cd "$X";sha256sum -c QRActualSamePeakPositiveGAndDimV5_2039.ACCEPTED.sha256 >/dev/null;for key in strict_exit K_exit import_audit_exit import_audit_K_exit;do grep -Fx "$key=0" QRActualSamePeakPositiveGAndDimV5_2039.status.txt;done)
(cd "$H";sha256sum -c STRONG49-WRAPPER-V5-ACCEPTED.sha256 >/dev/null;test "$(sha256sum FiniteStrong49FromPeak2039V5.olean|cut -d' ' -f1)" = fd904f434ecabb36f8353e0d3c742884bfce573cd95dca277261497f7ba723d6)
(cd "$C";sha256sum -c FiniteQR49LossCastV3_2039.ACCEPTED.sha256 >/dev/null;for key in strict_exit K_exit import_audit_exit import_audit_K_exit;do grep -Fx "$key=0" FiniteQR49LossCastV3_2039.status.txt;done)
test "$(sha256sum "$C/FiniteQR49LossCastV3_2039.olean"|cut -d' ' -f1)" = b91d1d8aadad97b2162f7fe204795a2b901727f1b5a832d6399f08ef86f42d8c
(cd "$AR";sha256sum -c QR-NATIVE-ARITHMETIC-ACCEPTED.sha256 >/dev/null;for n in QRNativeCycleSummedArithmeticV3_2039 QRNativeSummedArithmeticPilotV2_2039;do sha256sum -c "$n.ACCEPTED.sha256" >/dev/null;for key in strict_exit K_exit import_audit_exit import_audit_K_exit;do grep -Fx "$key=0" "$n.status.txt";done;done)
(cd "$SIGNED";sha256sum -c QR-NATIVE-SIGNED49-ACCEPTED.sha256 >/dev/null;sha256sum -c QRActualNative49FromPeakV6_2039.ACCEPTED.sha256 >/dev/null;for key in strict_exit K_exit import_audit_exit import_audit_K_exit;do grep -Fx "$key=0" QRActualNative49FromPeakV6_2039.status.txt;done)
(cd "$QR";for n in QRVertexCheck2039 QExactReject2039;do sha256sum -c "$n.checksums" >/dev/null;grep -Fx 'exit=0' "$n.kernel-v.exit";done)
(cd "$V24";for n in V24Exclusion1134 V24Reject1130 V24Convex1129 V24Bisect1128;do grep -E "  objects/$n.olean\$" SHA256SUMS | sha256sum -c -;done)
(cd "$RP";sha256sum -c QR-NATIVE-ROSTER-PURE-ACCEPTED.sha256 >/dev/null;for key in strict_exit K_exit import_audit_exit import_audit_K_exit;do grep -Fx "$key=0" QRNativeRosterArithmetic2039.status.txt;done)
(cd "$SCALAR";sha256sum -c QR-NATIVE-SCALAR-CONSUMER-ACCEPTED.sha256 >/dev/null;sha256sum -c FiniteQRNativeSummedSamePeakV8_2039.ACCEPTED.sha256 >/dev/null;for key in strict_exit K_exit import_audit_exit import_audit_K_exit;do grep -Fx "$key=0" FiniteQRNativeSummedSamePeakV8_2039.status.txt;done)
(cd "$PURE";sha256sum -c FINITE-RANK-ENUMERATION-ACCEPTED.sha256 >/dev/null;grep -Fx 'K_exit=0' FiniteRankEnumeration2039.status.txt)
(cd "$BR";sha256sum -c FINITE-POST-DP-ENUMERATION-ACCEPTED.sha256 >/dev/null;for n in FinitePostDPEnumeration2039 FinitePostDPEnumerationTypeAudit;do grep -Fx 'strict_exit=0' "$n.status.txt";grep -Fx 'K_exit=0' "$n.status.txt";done)
(cd "$SY";sha256sum -c DP29-SELECTED-SYMBOLIC-ACCEPTED.sha256 >/dev/null;for n in FBDP29TrimSelectedSymbolic2039 FAFB_DP29SpecializeSelectedSymbolic2039 DP29SymbolicTypeAudit;do grep -Fx 'K_exit=0' "$n.status.txt";done)
(cd "$FD";sha256sum -c FINITE-DISPATCH-ACCEPTED.sha256 >/dev/null;grep -Fx 'K_exit=0' FiniteDispatch2039.status.txt)
(cd "$EP";sha256sum -c FinitePostDPExecutableArithmetic2039.ACCEPTED.sha256 >/dev/null;grep -Fx 'strict_exit=0' FinitePostDPExecutableArithmetic2039.status.txt;grep -Fx 'K_exit=0' FinitePostDPExecutableArithmetic2039.status.txt)
(cd "$XC";sha256sum -c FINITE-POST-DP-EXECUTABLE-CORE-ACCEPTED.sha256 >/dev/null;for n in FinitePostDPExecutableBridge2039 FinitePostDPExecutableTypeAudit2039;do sha256sum -c "$n.ACCEPTED.sha256" >/dev/null;grep -Fx 'strict_exit=0' "$n.status.txt";grep -Fx 'K_exit=0' "$n.status.txt";done)
(cd "$WG";sha256sum -c FINITE-POST-DP-WIDTH-ACCEPTED.sha256 >/dev/null;for n in FinitePostDPWidthShardData2039 FinitePostDPDirectGridShards2039 FinitePostDPDirectGridTypeAudit2039;do sha256sum -c "$n.ACCEPTED.sha256" >/dev/null;grep -Fx 'strict_exit=0' "$n.status.txt";grep -Fx 'K_exit=0' "$n.status.txt";done)
(cd "$RS";sha256sum -c SOURCE-MANIFEST.sha256 >/dev/null)
(cd "$ARM";sha256sum -c QR-ACTUAL-NATIVE-ARM-CYCLE-ACCEPTED.sha256 >/dev/null;for key in strict_exit K_exit import_audit_exit import_audit_K_exit;do grep -Fx "$key=0" QRActualNativeArmCycleOfOfferV3_2039.status.txt;done)
(cd "$RG";sha256sum -c QR-NATIVE-ROSTER-GUARD-ACCEPTED.sha256 >/dev/null;for key in strict_exit K_exit import_audit_exit import_audit_K_exit;do grep -Fx "$key=0" QRNativeRosterGuardBridge2039.status.txt;done)
(cd "$PROFILE";sha256sum -c QR-NATIVE-PROFILE-TRANSPORT-ACCEPTED.sha256 >/dev/null;sha256sum -c QRActualNativeProfileTransportV2_2039.ACCEPTED.sha256 >/dev/null;for key in strict_exit K_exit import_audit_exit import_audit_K_exit;do grep -Fx "$key=0" QRActualNativeProfileTransportV2_2039.status.txt;done)
(cd "$FLEX";sha256sum -c FLEXIBLE-V4-SELECTED-ACCEPTED.sha256 >/dev/null;for key in strict_exit K_exit import_audit_exit import_audit_K_exit;do grep -Fx "$key=0" selected.status.txt;done)
(cd "$HOFF";sha256sum -c QR-HIGHOFF-ARM-ACCEPTED.sha256 >/dev/null)
(cd "$OV";sha256sum -c QRActualTerminalOverlapSumV5_2039.ACCEPTED.sha256 >/dev/null)
for spec in "$OWN:QROriginalOwnedCoreV5_2039:QR-OWNED-CORE-V5-ACCEPTED.sha256" "$WEAK8:QROriginalWeakSeedCoreV8_2039:QR-Weak-SeedCore-V8-ACCEPTED.sha256" "$WEAK10:QROriginalWeakProfileV10_2039:QR-Weak-Profile-V10-ACCEPTED.sha256" "$PIV:QRActualFramePivotInjectiveV4_2039:QR-ACTUAL-FRAME-PIVOT-V4-ACCEPTED.sha256" "$LAM:QRActualNativeLambdaFixedFibreV5_2039:QR-NATIVE-LAMBDA-FIBRE-V5-ACCEPTED.sha256" "$ANN:QRActualRowRangeAnn2039:QR-ROW-RANGE-ANN-ACCEPTED.sha256" "$JOINT:QRActualNativeJointRowSupplyV10_2039:QR-ACTUAL-JOINT-SUPPLY-V10-ACCEPTED.sha256" "$ROW:QRPhysicalRowPivotChartV2_2039:QR-ROW-PIVOT-CHART-ACCEPTED.sha256" "$CORE:QROverlapDepChartCoreV7_2039:QROverlapDepChartCoreV7_2039.ACCEPTED.sha256" "$CNT:QROverlapDepChartCountV8_2039:QROverlapDepChartCountV8_2039.ACCEPTED.sha256" "$DEP:QROverlapDepChartEvalV8_2039:QR-DEPENDENT-CHART-V9-ACCEPTED.sha256" "$GRAPH:QRChartGraphPivotsV9_2039:QRChartGraphPivotsV9_2039.ACCEPTED.sha256" "$SEL:QRChartSelectedColumnFramesV11_2039:QRChartSelectedColumnFramesV11_2039.ACCEPTED.sha256" "$COV:QRActualDependentOverlapCoverageV15_2039:QR-GRAPH-COVERAGE-V15-ACCEPTED.sha256" "$B2DONE:QRActualNativeSummedB2V27_2039:QR-ACTUAL-NATIVE-SUMMED-B2-V27-ACCEPTED.sha256";do
 IFS=: read -r dir m manifest <<< "$spec"; (cd "$dir";sha256sum -c "$manifest" >/dev/null;sha256sum -c "$m.checksums" >/dev/null;sha256sum -c "${m}Type.checksums" >/dev/null;for f in "$m.strict.exit" "$m.kernel.exit" "${m}Type.strict.exit" "${m}Type.kernel.exit";do grep -Fx 'exit=0' "$f";done)
done
(cd "$FB";for m in FBActualFlexibleRowsSelectedV5_2039 FBFlexibleJointSelectedV6_2039 FBFlexibleStrong50SelectedV6_2039 FBStrong50FullRosterSelectedV7_2039;do sha256sum -c "$m.checksums" >/dev/null;sha256sum -c "${m}Type.checksums" >/dev/null;for f in "$m.strict.exit" "$m.kernel.exit" "${m}Type.strict.exit" "${m}Type.kernel.exit";do grep -Fx 'exit=0' "$f";done;done)
test "$(sha256sum "$B2DONE/QRActualNativeSummedB2V27_2039.lean"|cut -d' ' -f1)" = bcbe7f791912b9e081a6c78c4c1afd365065edd0005ccdb15bb2f0979b8de35a
test "$(sha256sum "$B2DONE/QRActualNativeSummedB2V27_2039.olean"|cut -d' ' -f1)" = ec0238d743e2fc4363b2807654e09c44fc195bc58af90dc8c1bcc466383c4f39
exec 9>"$R/h3-dot-lean.lock";flock -n 9 || { echo 'Lock unavailable: no attempt';exit 5; }
mem=$(awk '/^MemAvailable:/{print $2}' /proc/meminfo)
[[ $mem -ge 5767168 ]] || { echo "Insufficient RAM $mem";exit 5; }
cap=4000; [[ $mem -lt 6710887 ]] || cap=4500; [[ $mem -lt 6815744 ]] || cap=4800
avail=$(df --output=avail -B1 "$R" | tail -1|tr -d ' ')
[[ $avail -ge 1717986919 ]] || { echo "Disk below 1.6GiB pre-start $avail";exit 5; }
mkdir "$W";W=$(cd "$W" && pwd)
# Generate proof-identical imports only after actual accepted V21 B2 above.
# The optional original guarded orbit bridge is a separate explicit parent choice.
modules=(QRActualNativeSamePeakOfOfferV8_2039 QRActualNativeGridOfOrbitV7_2039)
counts=(1 2)
if [[ ${H3_QR_FINAL_GUARD_PARENT_APPROVAL:-} == yes ]];then modules+=(QRNativeRosterGuardedOrbitBridgeV2_2039);counts+=(2);fi
P="$P" W="$W" INCLUDE_GUARD="${H3_QR_FINAL_GUARD_PARENT_APPROVAL:-}" python3 - <<'PY'
from pathlib import Path
import hashlib,os
P=Path(os.environ['P']);W=Path(os.environ['W'])
changes=[
('QRActualNativeSamePeakOfOfferV7_2039','QRActualNativeSamePeakOfOfferV8_2039','QRActualNativeSummedB2V13_2039','QRActualNativeSummedB2V27_2039','ab58a039a884659fb1ebaa09cb6e6489e9c615f0cef8c6ffc3e2fb5fa9998b62','04b3578b934d12042d62064381d0a2ce30c23fa36d77c537904dd7eb52f52db2'),
('QRActualNativeGridOfOrbitV6_2039','QRActualNativeGridOfOrbitV7_2039','QRActualNativeSamePeakOfOfferV7_2039','QRActualNativeSamePeakOfOfferV8_2039','7bb9ae745b60e609748b28dd2a4e9ae65c69cfa25ef6cc2e66f1d2ed33ef719d','478165d4a3b5206afc25fa976c8f43c207873e864bbeed5d8e542764943b3036')]
if os.environ['INCLUDE_GUARD']=='yes':changes.append(('QRNativeRosterGuardedOrbitBridge2039','QRNativeRosterGuardedOrbitBridgeV2_2039','QRActualNativeGridOfOrbitV6_2039','QRActualNativeGridOfOrbitV7_2039','e83447180fcd8696bd9ee1e0f0ffda7790286acfa5c136b3a8298e3bfd582481','b92ebc94169806823b1ad226589cc067c44d14fd043c82bdbb2aa3a5893a6970'))
rows=[]
for old,new,src,dst,sha,type_sha in changes:
 for suff,impold,impnew in [('',src,dst),('Type',old,new)]:
  p=P/(old+suff+'.lean');b=p.read_bytes();h=hashlib.sha256(b).hexdigest()
  assert h==(sha if suff=='' else type_sha)
  t=b.decode();oldline='import '+impold;newline='import '+impnew;assert t.count(oldline+'\n')==1
  u=t.replace(oldline+'\n',newline+'\n');assert [x for x in t.splitlines() if not x.startswith('import ')]==[x for x in u.splitlines() if not x.startswith('import ')]
  q=W/(new+suff+'.lean');q.write_text(u);rows.append(f'{h} {p.name} -> {hashlib.sha256(q.read_bytes()).hexdigest()} {q.name}: IMPORT ONLY\n')
(W/'exact-import-convergence.txt').write_text(''.join(rows))
PY
printf 'mem_available_kib=%s\nlean_cap_mib=%s\ndisk_available_bytes=%s\n' "$mem" "$cap" "$avail" > "$W/resource-gate.txt"
cd "$R/h3-dot-base-recovery/base/v";source env65.sh
export LEAN_PATH="$W:$B2DONE:$COV:$SEL:$GRAPH:$DEP:$CNT:$CORE:$ROW:$JOINT:$ANN:$LAM:$PIV:$FB:$WEAK10:$WEAK8:$OWN:$FLEX:$HOFF:$OV:$PROFILE:$ARM:$RG:$RP:$SCALAR:$WG:$XC:$EP:$PURE:$BR:$FD:$SY:$SIGNED:$AR:$QR:$V24/objects:$C:$X:$H:$Q:$S:$D:$B:$A:$F:$R/h3-dot-base-recovery/base/old/math-full:$LEAN_PATH" MIMALLOC_PURGE_DELAY=0
cd "$W";ulimit -s 262144
opts=(--load-dynlib="$ROOT65/runtime/n.so" -j1 -M"$cap" -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000)
for j in "${!modules[@]}";do
 n=${modules[$j]};count=${counts[$j]}
 set +e
 python3 "$P/run_monitored.py" 65 lean "${opts[@]}" -o "$n.olean" "$n.lean" > "$n.strict.log" 2>&1
 strict=$?;kernel=not_run;audit=not_run;kaudit=not_run
 if [[ $strict == 0 ]];then python3 "$P/run_monitored.py" 65 leanchecker -v "$n" > "$n.kernel.log" 2>&1;kernel=$?;fi
 if [[ $kernel == 0 ]];then python3 "$P/run_monitored.py" 65 lean "${opts[@]}" -o "${n}Type.olean" "${n}Type.lean" > "$n.type.log" 2>&1;audit=$?;fi
 if [[ $audit == 0 ]];then python3 "$P/run_monitored.py" 65 leanchecker -v "${n}Type" > "$n.type.kernel.log" 2>&1;kaudit=$?;fi
 set -e
 printf 'strict_exit=%s\nK_exit=%s\nimport_audit_exit=%s\nimport_audit_K_exit=%s\n' "$strict" "$kernel" "$audit" "$kaudit" > "$n.status.txt"
 cat "$n.status.txt";tail -5 "$n.strict.log"
 if [[ $strict != 0 || $kernel != 0 || $audit != 0 || $kaudit != 0 ]];then
    sha256sum "$n".* "${n}Type".* > "$n.FAILED.sha256";exit 6
 fi
 grep -Fx "replaying $n" "$n.kernel.log"
 grep -Fx "replaying ${n}Type" "$n.type.kernel.log"
 N="$n" COUNT="$count" python3 - <<'PY'
import re,os
for suf in ['strict.log','type.log']:
 s=open(os.environ['N']+'.'+suf).read()
 rows=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',s);none=s.count('does not depend on any axioms')
 assert len(rows)+none==int(os.environ['COUNT'])
 for row in rows:assert not {x.strip() for x in row.split(',') if x.strip()}-{'propext','Classical.choice','Quot.sound'}
 print(os.environ['N'],suf,'AXIOMS PASS',len(rows)+none)
PY
 sha256sum "$n".* "${n}Type".* > "$n.ACCEPTED.sha256"
done
sha256sum *.ACCEPTED.sha256 resource-gate.txt exact-import-convergence.txt > QR-NATIVE-FINAL-ASSEMBLY-ACCEPTED.sha256

