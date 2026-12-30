#!/bin/bash
# SOURCE-ONLY exact original Ridge scan705 adapter; actual Bank and ScanV dependencies. DO NOT run absent explicit root authorization.
# Uses accepted selected F+DP leaf modules unchanged; never broad original project import.
set -euo pipefail
R=${H3_RESTORE_WORKSPACE:-$(cd "$(dirname "$0")/.." && pwd)}
D=$R/h3-dot-fb-window;V=$R/h3-dot-integration-verified;C=$R/h3-dot-integration-candidates;B=$R/h3-dot-base-recovery/base/v
[[ $# == 1 && ! -e "$1" ]] || { echo 'usage: fresh-workdir';exit 5; }
W=$1;PHASE=ridge-v2;SCAN=$V/finite-postDP-scanV-eq-2039-v1;SCAN_NUM=f236b2e1282c9d53973200bca3c0131cfbb5d586ea911b1c46a22913e305689a;SCAN_BRIDGE=045c52d0f26bbd72d0f6f0a1da65fe6bebc61b91875d9282e5ffc3de0115212d
BANK=$V/former-bank-2039-v1;P_ACC=$V/former-ridge-scan-2039-v1
PURE=$V/finite-postDP-enumeration-2039-v1;BR=$V/finite-postDP-enumeration-2039-v3
EP=$V/finite-postDP-executable-core-2039-v1;XC=$V/finite-postDP-executable-core-2039-v3;CK=$V/former-checked-small-2039-v1;CP=$V/former-checked-proj-2039-v1;CS=$V/former-old-scope-2039-v1;OLD=$V/finite-postDP-old-keep-done1161-2039-v1
F=$V/selected-finite-core-2039-v1;A=$V/selected-DP29-stage-A2039-v1;DB=$V/selected-DP29-stage-B2039-v1;DC=$V/selected-DP29-stage-C2039-v1;SY=$V/selected-DP29-symbolic-2039-v1;FD=$V/finite-dispatch-2039-v1
check () { printf '%s  %s\n' "$2" "$1" | sha256sum -c -; }
# Mandatory immutable direct definition hashes, accepted status/manifest identity.
check "$PURE/FiniteRankEnumeration2039.olean" 909cd2d6de1fb37062114da5566e1c2e92e43a43b3ece60a825b4f32cb9dd386
check "$BR/FinitePostDPEnumeration2039.olean" ce1e7c61b394cb444a3480d5b55b28c94e1ff93656c20f68073b7c0c190d2a42
check "$F/SelectedActualFiniteCore2039.olean" 3b491adc368b20f6ec6eb5bfbfc85b4bb49083de6dd2fea32236776effde060f
check "$FD/FiniteDispatch2039.olean" 340f98109ed196b213b059838f4162935a10a380852607b1c022edbc14c60874
(cd "$F";sha256sum -c SELECTED-ACTUAL-FINITE-CORE.sha256 >/dev/null;sha256sum -c FAGuard2039.SHA256SUMS >/dev/null;sha256sum -c FinitePortNarrow2039.SHA256SUMS >/dev/null;grep -Fx 'K_exit=0' selected-core.accepted-status.txt)
for s in A B C;do case "$s" in A) X=$A;;B) X=$DB;;C) X=$DC;;esac;(cd "$X";sha256sum -c "DP-STAGE-$s-ACCEPTED.sha256" >/dev/null;grep -Fx 'strict_exit=0' stage.status.txt;grep -Fx 'K_exit=0' stage.status.txt;grep -Fx 'import_audit_exit=0' stage.status.txt;grep -Fx 'import_audit_K_exit=0' stage.status.txt);done
(cd "$SY";sha256sum -c DP29-SELECTED-SYMBOLIC-ACCEPTED.sha256 >/dev/null;for m in FBDP29TrimSelectedSymbolic2039 FAFB_DP29SpecializeSelectedSymbolic2039 DP29SymbolicTypeAudit;do grep -Fx 'K_exit=0' "$m.status.txt";done)
(cd "$FD";sha256sum -c FINITE-DISPATCH-ACCEPTED.sha256 >/dev/null;grep -Fx 'K_exit=0' FiniteDispatch2039.status.txt)
(cd "$BR";sha256sum -c FINITE-POST-DP-ENUMERATION-ACCEPTED.sha256 >/dev/null;grep -Fx 'K_exit=0' FinitePostDPEnumeration2039.status.txt;grep -Fx 'K_exit=0' FinitePostDPEnumerationTypeAudit.status.txt)
check "$EP/FinitePostDPExecutableArithmetic2039.olean" e33933508b9f5e97f3c149d9cf8572431a16c6a8145bae00b27d99679db5266a
check "$XC/FinitePostDPExecutableBridge2039.olean" f367ec9f5ebfa923f8bf98091e1967d74e47de4280878dba484b9a3bc01e2a88
check "$CS/FBPostDPOldScopeProjection2039.olean" 7aa5594de33b8ab5f0dbe2a44ed63d072208fefee667a7bec2f735042bb60995
(cd "$EP";sha256sum -c FinitePostDPExecutableArithmetic2039.ACCEPTED.sha256 >/dev/null;grep -Fx 'K_exit=0' FinitePostDPExecutableArithmetic2039.status.txt)
(cd "$XC";sha256sum -c FINITE-POST-DP-EXECUTABLE-CORE-ACCEPTED.sha256 >/dev/null;grep -Fx 'K_exit=0' FinitePostDPExecutableBridge2039.status.txt;grep -Fx 'K_exit=0' FinitePostDPExecutableTypeAudit2039.status.txt)
(cd "$CS";sha256sum -c FORMER-OLD-SCOPE-ACCEPTED.sha256 >/dev/null;grep -Fx 'K_exit=0' FBPostDPOldScopeProjection2039.status.txt;grep -Fx 'K_exit=0' FBPostDPOldScopeProjection2039Type.status.txt)
check "$OLD/FinitePostDPDone1161Consumer2039.olean" 33aad98b487eb1b2c855c9f3650373adb4c5a2c78f2dc3d0ada151004a005c35
check "$SCAN/FinitePostDPScanVNumeric2039.olean" "$SCAN_NUM"
check "$SCAN/FinitePostDPScanVEquality2039.olean" "$SCAN_BRIDGE"
check "$CK/FBFormerCheckedSmallBridge2039.olean" a68968c73aefca6699f1e787b8324ba15f0038fe1cb8e8ff45f864705364cab8
check "$CP/FBFormerCheckedProjection2039.olean" 60f43c0ed6e69e70841b67a94597fac857860fc73d0dfcd1a470cfae77e6203e
(cd "$OLD";sha256sum -c FINITE-POST-DP-OLD-KEEP-DONE1161-ACCEPTED.sha256 >/dev/null;grep -Fx 'K_exit=0' FinitePostDPDone1161Consumer2039.status.txt)
(cd "$SCAN";sha256sum -c FINITE-POST-DP-EQ-ACCEPTED.sha256 >/dev/null;grep -Fx 'strict_exit=0' FinitePostDPScanVNumeric2039.status.txt;grep -Fx 'K_exit=0' FinitePostDPScanVNumeric2039.status.txt;grep -Fx 'K_exit=0' FinitePostDPScanVEquality2039.status.txt;grep -Fx 'K_exit=0' FinitePostDPScanVEqualityTypeAudit2039.status.txt)
check "$BANK/FBFormerBankNumeric2039.olean" 35371b21b611204541421ce8c77bb2e046f951c0bb2ee1c5c951d759d6721eb3
check "$BANK/FBFormerBankBridge2039.olean" 589491c6a09f05889f0765ac5c8dd29887e40cf762d74fd65895ec833434c952
(cd "$BANK";sha256sum -c FORMER-BANK-ACCEPTED.sha256 >/dev/null;for m in FBFormerBankNumeric2039 FBFormerBankBridge2039 FBFormerBankBridge2039Type;do grep -Fx 'K_exit=0' "$m.status.txt";done)
check "$R/h3-dot-base-recovery/sources38/PaperPackage38/U2Convex29.lean" ee3dcd5096d4020bac70e8b74ef38f3d93a574a222d728ac2cb8c0e4176ed94d
check "$R/h3-dot-base-recovery/base/prev/source/Screen705.lean" 77cef9eaeed432d2069e0df2d2b5bdfb6023be34e5b47bbf9249401d6509bc99
P=FBFormerRidgeScanNumeric2039;M=FBFormerRidgeScanBridge2039
check "$P_ACC/$P.lean" cb2a999a3da6775adaab4edca43e61932aae626b7cf88b2cbc7c5bcebbb28a4b
check "$P_ACC/$P.olean" 8a7f049b6f4d9dce4132e82788efba94c02673efefc2395c5623108dfaef6371
check "$P_ACC/$P.status.txt" 36d3c5f4c3856ae7a45ca7d57bbb66059fd27fd63df5ec6d76da11bb2bac955a
check "$P_ACC/$P.strict.log" aa50da9fe8c6e0ca1d9255b707fca69613ec7856005b647bc63de2933676804f
check "$P_ACC/$P.independent.kernel" d37693e3b35c20cec371745fcc05e78859394cd56b021144d7e7922e4e2aaa83
(cd "$P_ACC";grep -Fx strict_exit=0 "$P.status.txt";grep -Fx K_exit=0 "$P.status.txt";grep -Fx "replaying $P" "$P.independent.kernel")
M_SRC=FBFormerRidgeScanBridge2039-v2-explicit-instance-source.lean
check "$D/$M_SRC" 46b6760baf2743e75d99863b51dac8ca0f6f1ff2be91be964441b1073e899fcb
(cd "$CK";sha256sum -c FORMER-CHECKED-SMALL-ACCEPTED.sha256 >/dev/null;grep -Fx 'K_exit=0' FBFormerCheckedSmallBridge2039.status.txt;grep -Fx 'K_exit=0' FBFormerCheckedSmallBridge2039Type.status.txt)
(cd "$CP";sha256sum -c FORMER-CHECKED-PROJ-ACCEPTED.sha256 >/dev/null;grep -Fx 'K_exit=0' FBFormerCheckedProjection2039.status.txt;grep -Fx 'K_exit=0' FBFormerCheckedProjection2039Type.status.txt)
check "$D/${M}Type.lean" 7f7ff53a82fa339fbef925a00c216303ffcf182f7e161cb2c305d9a4fe7fed61
mkdir "$W";W=$(cd "$W" && pwd)
cp "$D/${M}Type.lean" "$W/"
cp "$D/$M_SRC" "$W/$M.lean"
sha256sum "$PURE/FiniteRankEnumeration2039.olean" "$BR/FinitePostDPEnumeration2039.olean" "$F/SelectedActualFiniteCore2039.olean" "$FD/FiniteDispatch2039.olean" "$EP/FinitePostDPExecutableArithmetic2039.olean" "$XC/FinitePostDPExecutableBridge2039.olean" "$CS/FBPostDPOldScopeProjection2039.olean" "$OLD/FinitePostDPDone1161Consumer2039.olean" "$SCAN/FinitePostDPScanVNumeric2039.olean" "$SCAN/FinitePostDPScanVEquality2039.olean" "$CK/FBFormerCheckedSmallBridge2039.olean" "$CP/FBFormerCheckedProjection2039.olean" "$BANK/FBFormerBankNumeric2039.olean" "$BANK/FBFormerBankBridge2039.olean" "$P_ACC/$P.olean" > "$W/accepted-parent-direct.sha256"
exec 9>"$R/h3-dot-lean.lock";flock -n 9 || { echo 'shared lock busy; no proof started';exit 5; }
begin=$SECONDS
mem=$(awk '/^MemAvailable:/{print $2}' /proc/meminfo)
[[ $mem -ge 5700000 ]] || { echo "Insufficient memory $mem; no proof started";exit 5; }
cap=3850;if [[ $mem -ge 6710887 ]];then cap=4500;fi;if [[ $mem -ge 6815744 ]];then cap=4800;fi
printf 'mem_available_kib=%s\nlean_cap_mib=%s\n' "$mem" "$cap" > "$W/resource-gate.txt"
cd "$B";source env65.sh;export LEAN_PATH="$W:$R/h3-dot-base-recovery/base/old/math-full:$LEAN_PATH" MIMALLOC_PURGE_DELAY=0
cd "$W";ulimit -s 262144
export LEAN_PATH="$W:$P_ACC:$BANK:$SCAN:$CK:$CP:$OLD:$CS:$XC:$EP:$PURE:$BR:$FD:$SY:$DC:$DB:$A:$F:$LEAN_PATH"
opts=(--load-dynlib="$ROOT65/runtime/n.so" -j1 -M"$cap" -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000 -DmaxHeartbeats=6000000)
run_limited () {
 local remaining=$((55 - (SECONDS-begin)))
 [[ $remaining -gt 0 ]] || { echo 'overall proof slot exhausted';return 124; }
 local available=$(awk '/^MemAvailable:/{print $2}' /proc/meminfo)
 [[ $available -ge 5000000 ]] || { echo 'memory gate not met';return 5; }
 local dur=$remaining;if [[ $dur -gt 35 ]];then dur=35;fi
 python "$C/run_monitored.py" "$dur" "$@"
}
for N in "$M" "${M}Type";do
 set +e
 run_limited lean "${opts[@]}" -o "$N.olean" "$N.lean" > "$N.strict.log" 2>&1
 s=$?;k=not_run
 if [[ $s == 0 ]];then run_limited leanchecker -v "$N" > "$N.independent.kernel" 2>&1;k=$?;fi
 set -e
 printf 'strict_exit=%s\nK_exit=%s\n' "$s" "$k" > "$N.status.txt"
 cat "$N.status.txt" "$N.strict.log"
 [[ $s == 0 && $k == 0 ]] || exit 6
 grep -Fx "replaying $N" "$N.independent.kernel"
done
python - <<'PY'
import re
from pathlib import Path
for f in Path('.').glob('*.strict.log'):
 s=f.read_text();rows=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',s);none=s.count('does not depend on any axioms')
 target=Path(str(f).replace('.strict.log','.lean')).read_text().count('#print axioms')
 assert len(rows)+none==target,(f,len(rows),none,target)
 for row in rows:assert {x.strip() for x in row.split(',') if x.strip()}<={'propext','Classical.choice','Quot.sound'},(f,row)
 print('AXIOM AUDIT PASS',f,target)
PY
sha256sum *.lean *.olean *.strict.log *.independent.kernel *.status.txt resource-gate.txt accepted-parent-direct.sha256 > "FORMER-${PHASE^^}-ACCEPTED.sha256"
printf 'ALL REQUESTED STRICT/TYPE/K PASS elapsed=%s\n' "$((SECONDS-begin))"
