#!/bin/bash
# SOURCE-ONLY next exact Hard/Flow old positive checker slot. DO NOT run absent explicit root authorization.
# Uses accepted selected F+DP leaf modules unchanged; never broad original project import.
set -euo pipefail
R=${H3_RESTORE_WORKSPACE:-$(cd "$(dirname "$0")/.." && pwd)}
D=$R/h3-dot-fb-window;V=$R/h3-dot-integration-verified;C=$R/h3-dot-integration-candidates;B=$R/h3-dot-base-recovery/base/v
[[ $# == 2 && ! -e "$1" && ( "$2" == hard || "$2" == flow ) ]] || { echo 'usage: fresh-workdir hard|flow';exit 5; }
W=$1;PHASE=$2
PURE=$V/finite-postDP-enumeration-2039-v1;BR=$V/finite-postDP-enumeration-2039-v3
EP=$V/finite-postDP-executable-core-2039-v1;XC=$V/finite-postDP-executable-core-2039-v3;CS=$V/former-old-scope-2039-v1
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
if [[ $PHASE == hard ]];then
 P=FBFormerHardNumeric2039;M=FBFormerHardBridge2039
 check "$D/$P.lean" 8468154dd56ec02a64d3013ab2f6f27fda9981fe65d7b8f598e9c792251a9e10
 check "$D/$M.lean" 1d5eb298db64c7541e1fb2540870674b7fcc7422b5d6598d9533e5d2f74ec195
 check "$D/${M}Type.lean" ccb868c1f7f19c2cf0a371371f90f93d686a5d605ac99571eddf5bdca20c1f86
else
 P=FBFormerFlowNumeric2039;M=FBFormerFlowBridge2039
 check "$D/$P.lean" 74540bca87053556e774d58d2bca74c254292d9c7b3e242a9823ffee463ba7c2
 check "$D/$M.lean" 4c25c8253b783d9b6543fcd5477f16e25fb04dc9e7de5dcc8294f5f2eb0939b8
 check "$D/${M}Type.lean" 8126ac86d222753654ee4c587d20ff1e3fb46cf6d21d7416c5e6947b0c0774e9
fi
mkdir "$W";W=$(cd "$W" && pwd)
cp "$D/$P.lean" "$D/$M.lean" "$D/${M}Type.lean" "$W/"
sha256sum "$PURE/FiniteRankEnumeration2039.olean" "$BR/FinitePostDPEnumeration2039.olean" "$F/SelectedActualFiniteCore2039.olean" "$FD/FiniteDispatch2039.olean" "$EP/FinitePostDPExecutableArithmetic2039.olean" "$XC/FinitePostDPExecutableBridge2039.olean" "$CS/FBPostDPOldScopeProjection2039.olean" > "$W/accepted-parent-direct.sha256"
exec 9>"$R/h3-dot-lean.lock";flock -n 9 || { echo 'shared lock busy; no proof started';exit 5; }
begin=$SECONDS
mem=$(awk '/^MemAvailable:/{print $2}' /proc/meminfo)
[[ $mem -ge 5700000 ]] || { echo "Insufficient memory $mem; no proof started";exit 5; }
cap=3850;if [[ $mem -ge 6710887 ]];then cap=4500;fi;if [[ $mem -ge 6815744 ]];then cap=4800;fi
printf 'mem_available_kib=%s\nlean_cap_mib=%s\n' "$mem" "$cap" > "$W/resource-gate.txt"
cd "$B";source env65.sh;export LEAN_PATH="$W:$R/h3-dot-base-recovery/base/old/math-full:$LEAN_PATH" MIMALLOC_PURGE_DELAY=0
cd "$W";ulimit -s 262144
export LEAN_PATH="$W:$CS:$XC:$EP:$PURE:$BR:$FD:$SY:$DC:$DB:$A:$F:$LEAN_PATH"
opts=(--load-dynlib="$ROOT65/runtime/n.so" -j1 -M"$cap" -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000 -DmaxHeartbeats=6000000)
run_limited () {
 local remaining=$((55 - (SECONDS-begin)))
 [[ $remaining -gt 0 ]] || { echo 'overall proof slot exhausted';return 124; }
 local available=$(awk '/^MemAvailable:/{print $2}' /proc/meminfo)
 [[ $available -ge 5000000 ]] || { echo 'memory gate not met';return 5; }
 local dur=$remaining;if [[ $dur -gt 35 ]];then dur=35;fi
 python "$C/run_monitored.py" "$dur" "$@"
}
for N in "$P" "$M" "${M}Type";do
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
