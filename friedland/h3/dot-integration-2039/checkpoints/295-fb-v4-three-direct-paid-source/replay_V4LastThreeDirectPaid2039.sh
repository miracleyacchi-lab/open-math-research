#!/bin/bash
# Source-only exact FB three direct paid records runner; no actual original offer produced.
set -euo pipefail
R=${H3_RESTORE_WORKSPACE:-$(cd "$(dirname "$0")/.." && pwd)}
P=$R/h3-dot-integration-candidates
F=$R/h3-dot-integration-verified/selected-finite-core-2039-v1
A=$R/h3-dot-integration-verified/selected-DP29-stage-A2039-v1
B=$R/h3-dot-integration-verified/selected-DP29-stage-B2039-v1
D=$R/h3-dot-integration-verified/selected-DP29-stage-C2039-v1
S=$R/h3-dot-integration-verified/strong49-selected-2039-v1
Q=$R/h3-dot-fa-window/qr-low49-selected-2039-v4
X=$R/h3-dot-integration-verified/selected-flexible-v4-2039-v2
C8=$R/h3-dot-fa-window/qr-flexible-weak2039-v8
C10=$R/h3-dot-fa-window/qr-flexible-weak2039-v10
H=$R/h3-dot-integration-verified/strong49-wrapper-v5-2039
S985=$R/h3-dot-integration-verified/finite-scalar985-2039-v1
V4=$R/h3-dot-integration-verified/finite-v4-three-scalar-2039-v1
FB=$R/h3-dot-fb-lead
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
[[ $# -eq 1 && ! -e "$1" && ${H3_V4_DIRECT_PAID_PARENT_APPROVAL:-} == yes ]] || { echo 'need fresh workdir and explicit parent slot';exit 5; }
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
(cd "$X";sha256sum -c FLEXIBLE-V4-SELECTED-ACCEPTED.sha256 >/dev/null;grep -Fx 'strict_exit=0' selected.status.txt;grep -Fx 'K_exit=0' selected.status.txt;grep -Fx 'import_audit_exit=0' selected.status.txt;grep -Fx 'import_audit_K_exit=0' selected.status.txt)
for pair in "$C8:QROriginalWeakSeedCoreV8_2039:QR-Weak-SeedCore-V8-ACCEPTED.sha256" "$C10:QROriginalWeakProfileV10_2039:QR-Weak-Profile-V10-ACCEPTED.sha256";do
 IFS=: read -r dir mod manifest <<< "$pair"
 (cd "$dir";sha256sum -c "$manifest" >/dev/null;sha256sum -c "$mod.checksums" >/dev/null;sha256sum -c "${mod}Type.checksums" >/dev/null
  for f in "$mod.strict.exit" "$mod.kernel.exit" "${mod}Type.strict.exit" "${mod}Type.kernel.exit";do grep -Fx 'exit=0' "$f";done)
done
test "$(sha256sum "$C8/QROriginalWeakSeedCoreV8_2039.olean"|cut -d' ' -f1)" = 3fc9fd776bf0948d16394e21207627d4eab852b721c20a291be8c17b4dc282bf
test "$(sha256sum "$C10/QROriginalWeakProfileV10_2039.olean"|cut -d' ' -f1)" = 4cc40da26a84cfc73e455c4155a51a732fb51b6b53326e4c2329ee9d4e5bfb8b
(cd "$PT";sha256sum -c QRActualNativeProfileTransportV2_2039.ACCEPTED.sha256 >/dev/null;for key in strict_exit K_exit import_audit_exit import_audit_K_exit;do grep -Fx "$key=0" QRActualNativeProfileTransportV2_2039.status.txt;done)
(cd "$H";sha256sum -c STRONG49-WRAPPER-V5-ACCEPTED.sha256 >/dev/null)
(cd "$S985";sha256sum -c SCALAR985-SELECTED-ACCEPTED.sha256 >/dev/null;sha256sum -c FiniteScalarCuts9852039V2.accepted.sha256 >/dev/null)
(cd "$V4";sha256sum -c V4-THREE-SCALAR-ACCEPTED.sha256 >/dev/null;for key in strict_exit K_exit import_audit_exit import_audit_K_exit;do grep -Fx "$key=0" status.txt;done)
(cd "$OC";sha256sum -c QR-OWNED-CORE-V5-ACCEPTED.sha256 >/dev/null;sha256sum -c QROriginalOwnedCoreV5_2039.checksums >/dev/null;sha256sum -c QROriginalOwnedCoreV5_2039Type.checksums >/dev/null
 for f in QROriginalOwnedCoreV5_2039.strict.exit QROriginalOwnedCoreV5_2039.kernel.exit QROriginalOwnedCoreV5_2039Type.strict.exit QROriginalOwnedCoreV5_2039Type.kernel.exit;do grep -Fx 'exit=0' "$f";done)
test "$(sha256sum "$OC/QROriginalOwnedCoreV5_2039.olean"|cut -d' ' -f1)" = 2a4f31b18f4d03658553dc598f7a31afc2249d52e9c7ff7e64be434f282cbeac
test "$(sha256sum "$PT/QRActualNativeProfileTransportV2_2039.olean"|cut -d' ' -f1)" = 7529ed2cda73b38c135f5b7350938fe78140dac5e38c2f0d6df7762b20911ea2
(cd "$FB";for mod in FBActualFlexibleRowsSelectedV5_2039 FBFlexibleJointSelectedV6_2039 FBFlexibleStrong50SelectedV6_2039 FBStrong50FullRosterSelectedV7_2039;do
 sha256sum -c "$mod.checksums" >/dev/null;sha256sum -c "${mod}Type.checksums" >/dev/null
 for f in "$mod.strict.exit" "$mod.kernel.exit" "${mod}Type.strict.exit" "${mod}Type.kernel.exit";do grep -Fx 'exit=0' "$f";done
done
python3 - <<'PYI'
import json,hashlib
from pathlib import Path
rows=json.loads(Path("FB-Owner-Joint-Verified-SHA256.json").read_text())
for name,size,sha,*_ in rows:
 if name.startswith(("FBOwnerRowsInImagesV3.","FBOwnerRowsInImagesV3Type.","FBOwnerPolynomialRowsV3.","FBOwnerPolynomialRowsV3Type.")):
  p=Path(name)
  assert p.stat().st_size==size and hashlib.sha256(p.read_bytes()).hexdigest()==sha,name
print("Exact accepted generic owner dependencies SHA PASS")
PYI
)
(cd "$VG";sha256sum -c V4-ACTUAL-GEOMETRY-CONDITIONAL-ACCEPTED.sha256 >/dev/null;sha256sum -c FiniteV4GeometryFromOrbit2039V5.ACCEPTED.sha256 >/dev/null;for key in strict_exit K_exit import_audit_exit import_audit_K_exit;do grep -Fx "$key=0" FiniteV4GeometryFromOrbit2039V5.status.txt;done)
(cd "$PURE";sha256sum -c FINITE-RANK-ENUMERATION-ACCEPTED.sha256 >/dev/null;grep -Fx 'K_exit=0' FiniteRankEnumeration2039.status.txt)
(cd "$BR";sha256sum -c FINITE-POST-DP-ENUMERATION-ACCEPTED.sha256 >/dev/null;for n in FinitePostDPEnumeration2039 FinitePostDPEnumerationTypeAudit;do grep -Fx 'strict_exit=0' "$n.status.txt";grep -Fx 'K_exit=0' "$n.status.txt";done)
(cd "$SY";sha256sum -c DP29-SELECTED-SYMBOLIC-ACCEPTED.sha256 >/dev/null;for n in FBDP29TrimSelectedSymbolic2039 FAFB_DP29SpecializeSelectedSymbolic2039 DP29SymbolicTypeAudit;do grep -Fx 'K_exit=0' "$n.status.txt";done)
(cd "$FD";sha256sum -c FINITE-DISPATCH-ACCEPTED.sha256 >/dev/null;grep -Fx 'K_exit=0' FiniteDispatch2039.status.txt)
(cd "$EP";sha256sum -c FinitePostDPExecutableArithmetic2039.ACCEPTED.sha256 >/dev/null;grep -Fx 'strict_exit=0' FinitePostDPExecutableArithmetic2039.status.txt;grep -Fx 'K_exit=0' FinitePostDPExecutableArithmetic2039.status.txt)
(cd "$XC";sha256sum -c FINITE-POST-DP-EXECUTABLE-CORE-ACCEPTED.sha256 >/dev/null;for n in FinitePostDPExecutableBridge2039 FinitePostDPExecutableTypeAudit2039;do sha256sum -c "$n.ACCEPTED.sha256" >/dev/null;grep -Fx 'strict_exit=0' "$n.status.txt";grep -Fx 'K_exit=0' "$n.status.txt";done)
(cd "$WG";sha256sum -c FINITE-POST-DP-WIDTH-ACCEPTED.sha256 >/dev/null;for n in FinitePostDPWidthShardData2039 FinitePostDPDirectGridShards2039 FinitePostDPDirectGridTypeAudit2039;do sha256sum -c "$n.ACCEPTED.sha256" >/dev/null;grep -Fx 'strict_exit=0' "$n.status.txt";grep -Fx 'K_exit=0' "$n.status.txt";done)
(cd "$PO";sha256sum -c GRID-PAID-OR-ACCEPTED.sha256 >/dev/null;for n in FinitePostDPGridPaidChecksOr2039 FinitePostDPGridPaidChecksOrTypeAudit2039;do sha256sum -c "$n.ACCEPTED.sha256" >/dev/null;grep -Fx 'strict_exit=0' "$n.status.txt";grep -Fx 'K_exit=0' "$n.status.txt";done)
exec 9>"$R/h3-dot-lean.lock";flock -n 9 || { echo 'Lock unavailable: no attempt';exit 5; }
mem=$(awk '/^MemAvailable:/{print $2}' /proc/meminfo)
[[ $mem -ge 5767168 ]] || { echo "Insufficient RAM $mem";exit 5; }
cap=4000; [[ $mem -lt 6710887 ]] || cap=4500; [[ $mem -lt 6815744 ]] || cap=4800
avail=$(df --output=avail -B1 "$R" | tail -1|tr -d ' ')
[[ $avail -ge 1717986919 ]] || { echo "Disk below 1.6GiB pre-start $avail";exit 5; }
mkdir "$W";W=$(cd "$W" && pwd)
# No true original offer, no extra cut or width evaluation.
modules=(FiniteV4LastThreeDirectPaid2039)
counts=(7)
for n in "${modules[@]}";do cp "$P"/"$n".lean "$P"/"${n}Type".lean "$W/";done
printf 'mem_available_kib=%s\nlean_cap_mib=%s\ndisk_available_bytes=%s\n' "$mem" "$cap" "$avail" > "$W/resource-gate.txt"
cd "$R/h3-dot-base-recovery/base/v";source env65.sh
export LEAN_PATH="$W:$PO:$WG:$XC:$EP:$PURE:$BR:$FD:$SY:$VG:$PT:$V4:$S985:$H:$FB:$OC:$C10:$C8:$X:$Q:$S:$D:$B:$A:$F:$R/h3-dot-base-recovery/base/old/math-full:$LEAN_PATH" MIMALLOC_PURGE_DELAY=0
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
sha256sum *.ACCEPTED.sha256 resource-gate.txt > V4-LAST-THREE-DIRECT-PAID-ACCEPTED.sha256

