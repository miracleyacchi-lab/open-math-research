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
QWIDTH="$R/h3-dot-fa-window/qr-local-widthone-2039-v4"
(cd "$QWIDTH";sha256sum -c QRSameWidthOneLocalV4_2039.ACCEPTED.sha256 >/dev/null;sha256sum -c QRSameWidthOneLocalV4_2039.checksums >/dev/null)
MONITOR="$C/run_monitored.py"
CHUNK="$R/h3-dot-integration-verified/qr-native-roster-chunk00-2039-v1"
(cd "$CHUNK";sha256sum -c QR-NATIVE-ROSTER-CHUNK00-ACCEPTED.sha256 >/dev/null)
PAIDOR="$R/h3-dot-integration-verified/finite-postDP-grid-paid-or-2039-v1"
(cd "$PAIDOR";sha256sum -c FinitePostDPGridPaidChecksOr2039.ACCEPTED.sha256 >/dev/null;grep -Fx "strict_exit=0" FinitePostDPGridPaidChecksOr2039.status.txt;grep -Fx "K_exit=0" FinitePostDPGridPaidChecksOr2039.status.txt)
LOCALPREFIX="$W:$QB:$QWIDTH:$QT:$QS:$QG:$QH:$N:$Q:$J:$H:$D:$B:$A:$F"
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
FINAL="$R/h3-dot-integration-verified/qr-native-final-orbit-2039-v1"
(cd "$FINAL";sha256sum -c QR-NATIVE-FINAL-ASSEMBLY-ACCEPTED.sha256 >/dev/null)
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
EXTRA=""
while IFS='|' read -r d man hash; do
  [[ -n "$d" ]] || continue
  dir="$I/$d"
  (cd "$dir"; printf '%s  %s\n' "$hash" "$man" | sha256sum -c -; sha256sum -c "$man" >/dev/null)
  EXTRA="$EXTRA:$dir"
done <<'PROVIDERS'
finite-postDP-rank-band-proof-2039-v1|RANK-BAND-PROOF-ACCEPTED.sha256|61079e4b5ccfbfd76f89ddb4bc9efb8c5ef29a264c5ddde42d8c13aa18c48797
fa-13x21-one-width-predecessors-2039-v1|ONE-WIDTH-PREDECESSORS-ACCEPTED.sha256|7cd4ad8260904c49e1c714995eaa95b0ed7b31f0bcc8a58d170e2d5735b5315e
former-old-prefix-2039-v1|FORMER-OLD-PREFIX-ACCEPTED.sha256|34339537fea2b7f782ddec3cc9df730d5a0867dd3253af0b5ecfb322a2de7f76
former-hard-2039-v1|FORMER-HARD-ACCEPTED.sha256|1205717d3fb32cbf8a5cd85d2d88f83dd21fcf0c34e22ae2d48817cec2df0e2e
former-flow-2039-v1|FORMER-FLOW-ACCEPTED.sha256|3775c09162ea62f4bc986dc89be605dfa226e4788d16b7f6be67c1f94cb12a60
former-old-or-2039-v1|FORMER-OLD-OR-ACCEPTED.sha256|d1652dd31990eb7de94dc6d68f0945e669bab4188452e307a515d109b766d812
former-old-scope-2039-v1|FORMER-OLD-SCOPE-ACCEPTED.sha256|57f38628004ff09601c0a2a4ec321cdfb03c825f3913d5fe4a92d1616cf6ec06
finite-postDP-old-keep-done1161-2039-v1|FINITE-POST-DP-OLD-KEEP-DONE1161-ACCEPTED.sha256|8d99e7a8c41df8908a842b0632043b86e8cc94235f8606c096598efab5746bfa
former-checked-small-2039-v1|FORMER-CHECKED-SMALL-ACCEPTED.sha256|5d1198d7ca9eeb07343e1f0c2225e68aba3d147ace3b1343f4a4f341957651e4
former-checked-proj-2039-v1|FORMER-CHECKED-PROJ-ACCEPTED.sha256|27909bf4879c2fcb63d4019dc6d39ca2c8094c9efed5f34ceaef741de8ad50a7
former-bank-2039-v1|FORMER-BANK-ACCEPTED.sha256|5870fbf9bd10aab7bbc1186169494b2205473a7e2ca975f0c58c574ee5b5244f
former-ridge-scan-2039-v2|FORMER-RIDGE-V2-ACCEPTED.sha256|b4efdb4fe060608ca9941fadf57f402ddead116b391eee460dc0d6f744be4ab2
finite-postDP-scanV-eq-2039-v1|FINITE-POST-DP-EQ-ACCEPTED.sha256|218b53264a89ccdcdf3cb723268da36127d6c87277ce40c0b2a3ce734f7aeb9f
fa1321-fc985-supplied-eight-2039-v1|FORMER-FC985-SUPPLIED-13X21-ACCEPTED.sha256|1a916faf3e522abc37311ea0a56f748f4d6aecb432a65ef351d5aa32c4308c3d
PROVIDERS
RIDGE1="$I/former-ridge-scan-2039-v1"
(cd "$RIDGE1"; printf '%s  %s\n' '8a7f049b6f4d9dce4132e82788efba94c02673efefc2395c5623108dfaef6371' FBFormerRidgeScanNumeric2039.olean | sha256sum -c -; grep -Fx strict_exit=0 FBFormerRidgeScanNumeric2039.status.txt; grep -Fx K_exit=0 FBFormerRidgeScanNumeric2039.status.txt)
EXTRA="${EXTRA#:}:$RIDGE1"
(cd "$W"; printf '%s  %s\n' '98494a9055c556d7d7c692eb9c1179c2b4973037f441e59cb960888de4767086' QRW13SmallBankPostDPFARecord2039.checksums 'e3b9ed13ee71e5ff167c000b3dec076b6cf72a9dfe90feea1dc63271cac831f8' QRW13SmallBankPostDPFARecord2039Type.checksums | sha256sum -c -; for m in QRW13SmallBankPostDPFARecord2039 QRW13SmallBankPostDPFARecord2039Type;do sha256sum -c "$m.checksums" >/dev/null;for f in "$m.strict.exit" "$m.kernel.exit";do grep -Fx 'exit=0' "$f";done;done)
exec 9>"$R/h3-dot-lean.lock";flock -w 120 9
mem=$(awk '/MemAvailable/{print $2}' /proc/meminfo); free=$(df -Pk "$W"|awk 'NR==2{print $4}');echo "mem=$mem disk=$free"; [[ "$mem" -ge 6500000 && "$free" -ge 1677722 ]]
cd "$V";source env65.sh
export LEAN_PATH="$EXTRA:$LOCALPREFIX:$PAIDOR:$CHUNK:$FINAL:$B2DONE:$COV:$SEL:$GRAPH:$DEP:$CNT:$CORE:$ROW:$JOINT:$ANN:$LAM:$PIV:$FB:$WEAK10:$WEAK8:$OWN:$FLEX:$HOFF:$OV:$PROFILE:$ARM:$RG:$RP:$SCALAR:$WG:$XC:$EP:$PURE:$BR:$FD:$SY:$SIGNED:$AR:$QR:$V24/objects:$C:$X:$H:$Q:$S:$D:$B:$A:$F:$R/h3-dot-base-recovery/base/old/math-full:$LEAN_PATH:$ROOT65/check65/local-objects" MIMALLOC_PURGE_DELAY=0
cd "$W";ulimit -s 262144
opts=(--load-dynlib="$ROOT65/runtime/n.so" -j1 -M4000 -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000 -DmaxHeartbeats=6000000)
start=$SECONDS
for M in "$@";do
  while read -r mod;do
    if [[ -e "$W/$mod.lean" && ! -e "$W/$mod.olean" ]];then
      case "$mod" in FBV4SubfamilyIntoFullLocal) [[ -e "$QS/$mod.olean" ]] && cmp "$W/$mod.lean" "$QS/$mod.lean" || exit 8;;*) echo "missing checked local module $mod";exit 8;;esac
    fi
  done < <(sed -n 's/^import \([^ ]*\)$/\1/p' "$M.lean")
 if [[ "$M" == FASelected1321ThirdRankBandTypeAuditV2_2039 ]]; then
  (cd "$W"; sha256sum -c FASelected1321ThirdRankBandV1_2039.checksums >/dev/null; grep -Fx exit=0 FASelected1321ThirdRankBandV1_2039.strict.exit; grep -Fx exit=0 FASelected1321ThirdRankBandV1_2039.kernel.exit)
  todo=("$M")
 else todo=("$M" "${M}Type"); fi
 for T in "${todo[@]}";do
  [[ ! -e "$T.strict.log" && ! -e "$T.kernel.log" ]] || { echo 'immutable log exists';exit 5; }
  (( SECONDS-start<130-6 )) || { echo 'bounded slot exhausted';exit 0;}
  n=$((130-(SECONDS-start))); ((n>60)) && n=60
  set +e
  python3 "$MONITOR" "$n" lean "${opts[@]}" -o "$T.olean" "$T.lean" >"$T.strict.log" 2>&1;a=$?;set -e;echo "exit=$a" >"$T.strict.exit";tail -35 "$T.strict.log"
  [[ "$a" == 0 ]] || exit "$a"
  ((SECONDS-start<130-5)) || { echo 'bounded slot exhausted before K (not accepted)';exit 0;}
  n=$((130-(SECONDS-start))); ((n>60)) && n=60
  set +e
  python3 "$MONITOR" "$n" leanchecker -v "$T" >"$T.kernel.log" 2>&1;b=$?;set -e;echo "exit=$b" >"$T.kernel.exit";cat "$T.kernel.log"
  [[ "$b" == 0 ]] || exit "$b"
  grep -Fx "replaying $T" "$T.kernel.log"
  sha256sum "$T.lean" "$T.olean" "$T.strict.log" "$T.strict.exit" "$T.kernel.log" "$T.kernel.exit" >"$T.checksums"
 done
 echo "COMPLETE $M"
done
