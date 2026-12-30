#!/bin/bash
# SOURCE-ONLY next exact Checked projection/small scalar/table slot. DO NOT run absent explicit root authorization.
# Uses accepted selected F+DP leaf modules unchanged; never broad original project import.
set -euo pipefail
R=${H3_RESTORE_WORKSPACE:-$(cd "$(dirname "$0")/.." && pwd)}
D=$R/h3-dot-fb-window;V=$R/h3-dot-integration-verified;C=$R/h3-dot-integration-candidates;B=$R/h3-dot-base-recovery/base/v
[[ $# -ge 2 && ! -e "$1" && ( ( "$2" == checked-proj && $# == 2 ) || ( "$2" == checked-small && $# == 4 ) || ( "$2" == table && $# == 2 ) ) ]] || { echo 'usage: fresh-workdir checked-proj|table OR fresh-workdir checked-small accepted-proj-dir sha';exit 5; }
W=$1;PHASE=$2
CP=;if [[ $PHASE == checked-small ]];then CP=$(cd "$3" && pwd);CP_SHA=$4;fi
PURE=$V/finite-postDP-enumeration-2039-v1;BR=$V/finite-postDP-enumeration-2039-v3
EP=$V/finite-postDP-executable-core-2039-v1;XC=$V/finite-postDP-executable-core-2039-v3;CS=$V/former-old-scope-2039-v1;OLD=$V/finite-postDP-old-keep-done1161-2039-v1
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
P=;M_SRC=
case "$PHASE" in
 checked-proj)
  M=FBFormerCheckedProjection2039
  check "$D/$M.lean" d41697e917dba26eec2b37f812b42a1fd1c81a85edee3552e36c063fe9fcee53
  check "$D/${M}Type.lean" daa0d15fa99e5bb74270a7d0f6c195533bce8b29acef461e5d544bf9b9b45599
 ;;
 checked-small)
  check "$CP/FBFormerCheckedProjection2039.olean" "$CP_SHA"
  (cd "$CP";sha256sum -c FORMER-CHECKED-PROJ-ACCEPTED.sha256 >/dev/null;grep -Fx 'K_exit=0' FBFormerCheckedProjection2039.status.txt;grep -Fx 'K_exit=0' FBFormerCheckedProjection2039Type.status.txt)
  P=FBFormerCheckedSmallNumeric2039;M=FBFormerCheckedSmallBridge2039
  check "$D/$P.lean" 8a57aed3d71a911f0b96dcec5e7f10bd02bf70f75165012348470a6b27c00946
  check "$D/$M.lean" f886f8718bfee173586a46876fa2fcd93e44f3622fdce447e1ca001f4d4c1a77
  check "$D/${M}Type.lean" b9c6c01e9dc8d55f449eaeec82cd8f944f5ec22e708d6d4dbd28d649d8112701
 ;;
 table)
  check "$OLD/FinitePostDPDone1161Consumer2039.olean" 33aad98b487eb1b2c855c9f3650373adb4c5a2c78f2dc3d0ada151004a005c35
  (cd "$OLD";sha256sum -c FINITE-POST-DP-OLD-KEEP-DONE1161-ACCEPTED.sha256 >/dev/null;grep -Fx 'K_exit=0' FinitePostDPDone1161Consumer2039.status.txt)
  P=FBFormerTableNumeric2039;M=FBFormerTableBridge2039
  M_SRC=FBFormerTableBridge2039-v2-rank-target-source.lean
  check "$D/$P.lean" d2bf6a25adcd20241974e493dc79f1862123acfed910ad2f848757793d1cf72d
  check "$D/$M_SRC" 5209d28cc92e33a030c166736076e9d153334fb9784ca541d64915c02eb7cf13
  check "$D/${M}Type.lean" 8d8d0028eaa96ad2e6250567c67743a085bb6ca1cab14c164add60bf24733857
 ;;
esac
mkdir "$W";W=$(cd "$W" && pwd)
if [[ -z $M_SRC ]];then M_SRC="$M.lean";fi
cp "$D/$M_SRC" "$W/$M.lean"
cp "$D/${M}Type.lean" "$W/"
if [[ -n $P ]];then cp "$D/$P.lean" "$W/";fi
sha256sum "$PURE/FiniteRankEnumeration2039.olean" "$BR/FinitePostDPEnumeration2039.olean" "$F/SelectedActualFiniteCore2039.olean" "$FD/FiniteDispatch2039.olean" "$EP/FinitePostDPExecutableArithmetic2039.olean" "$XC/FinitePostDPExecutableBridge2039.olean" "$CS/FBPostDPOldScopeProjection2039.olean" > "$W/accepted-parent-direct.sha256"
if [[ -n $CP ]];then sha256sum "$CP/FBFormerCheckedProjection2039.olean" >> "$W/accepted-parent-direct.sha256";fi
if [[ $PHASE == table ]];then sha256sum "$OLD/FinitePostDPDone1161Consumer2039.olean" >> "$W/accepted-parent-direct.sha256";fi
exec 9>"$R/h3-dot-lean.lock";flock -n 9 || { echo 'shared lock busy; no proof started';exit 5; }
begin=$SECONDS
mem=$(awk '/^MemAvailable:/{print $2}' /proc/meminfo)
[[ $mem -ge 5700000 ]] || { echo "Insufficient memory $mem; no proof started";exit 5; }
cap=3850;if [[ $mem -ge 6710887 ]];then cap=4500;fi;if [[ $mem -ge 6815744 ]];then cap=4800;fi
printf 'mem_available_kib=%s\nlean_cap_mib=%s\n' "$mem" "$cap" > "$W/resource-gate.txt"
cd "$B";source env65.sh;export LEAN_PATH="$W:$R/h3-dot-base-recovery/base/old/math-full:$LEAN_PATH" MIMALLOC_PURGE_DELAY=0
cd "$W";ulimit -s 262144
export LEAN_PATH="$W:$OLD:$CS:$XC:$EP:$PURE:$BR:$FD:$SY:$DC:$DB:$A:$F:$LEAN_PATH"
if [[ -n $CP ]];then export LEAN_PATH="$W:$CP:$LEAN_PATH";fi
opts=(--load-dynlib="$ROOT65/runtime/n.so" -j1 -M"$cap" -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000 -DmaxHeartbeats=6000000)
run_limited () {
 local remaining=$((55 - (SECONDS-begin)))
 [[ $remaining -gt 0 ]] || { echo 'overall proof slot exhausted';return 124; }
 local available=$(awk '/^MemAvailable:/{print $2}' /proc/meminfo)
 [[ $available -ge 5000000 ]] || { echo 'memory gate not met';return 5; }
 local dur=$remaining;if [[ $dur -gt 35 ]];then dur=35;fi
 python "$C/run_monitored.py" "$dur" "$@"
}
mods=("$M" "${M}Type");if [[ -n $P ]];then mods=("$P" "${mods[@]}");fi
for N in "${mods[@]}";do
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
