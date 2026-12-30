#!/bin/bash
# SOURCE-ONLY tiny exact local proof-record composition; DO NOT run absent parent authorization.
# Uses accepted selected F+DP leaf modules unchanged; never broad original project import.
set -euo pipefail
R=${H3_RESTORE_WORKSPACE:-$(cd "$(dirname "$0")/.." && pwd)}
D=$R/h3-dot-fb-window;V=$R/h3-dot-integration-verified;C=$R/h3-dot-integration-candidates;B=$R/h3-dot-base-recovery/base/v
[[ $# == 1 && ! -e "$1" ]] || { echo 'usage: fresh-workdir';exit 5; }
W=$1;PHASE=records
PRE=$V/fa-13x21-one-width-predecessors-2039-v1
ONE_SHA=c96b8d8159098f8895ece3374175ce9b7ed01aebce5b8f8ac29c14e5c69dc074
DATA_SHA=f5c66cd1814159de8426822d50b315f0832ca4014672f571b3a94489f298735f
CERT_SHA=09a55a29407223a20317647d1d6c0cb61a93a05834039168f7277f4b8a3211ca
WC=$V/former-width-consumer-2039-v1;WM=$V/former-width-metadata-2039-v2;PO=$V/finite-postDP-grid-paid-or-2039-v1
PURE=$V/finite-postDP-enumeration-2039-v1;BR=$V/finite-postDP-enumeration-2039-v3
GRID=$V/finite-postDP-width-grid-2039-v1;OLD=$V/finite-postDP-old-keep-done1161-2039-v1;PF=$V/former-old-prefix-2039-v1
EP=$V/finite-postDP-executable-core-2039-v1;XC=$V/finite-postDP-executable-core-2039-v3;CS=$V/former-old-scope-2039-v1;OR=$V/former-old-or-2039-v1;HD=$V/former-hard-2039-v1;FL=$V/former-flow-2039-v1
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
check "$OR/FBPostDPOldChecksOr2039.olean" 157e5800987c93f32bbce2c929a9524bb8507cfdc75bb28f953210e492feedc7
check "$HD/FBFormerHardBridge2039.olean" c64c048d158425c6d238712cc18d78a0ab35c93c96509d244206b4b0a85e3440
check "$FL/FBFormerFlowBridge2039.olean" 084beaa079a7364d38171809747137607dcfbe9e2f3633b6b4bc86a298ef486b
(cd "$EP";sha256sum -c FinitePostDPExecutableArithmetic2039.ACCEPTED.sha256 >/dev/null;grep -Fx 'K_exit=0' FinitePostDPExecutableArithmetic2039.status.txt)
(cd "$XC";sha256sum -c FINITE-POST-DP-EXECUTABLE-CORE-ACCEPTED.sha256 >/dev/null;grep -Fx 'K_exit=0' FinitePostDPExecutableBridge2039.status.txt)
(cd "$CS";sha256sum -c FORMER-OLD-SCOPE-ACCEPTED.sha256 >/dev/null;grep -Fx 'K_exit=0' FBPostDPOldScopeProjection2039.status.txt;grep -Fx 'K_exit=0' FBPostDPOldScopeProjection2039Type.status.txt)
(cd "$OR";sha256sum -c FORMER-OLD-OR-ACCEPTED.sha256 >/dev/null;grep -Fx 'K_exit=0' FBPostDPOldChecksOr2039.status.txt;grep -Fx 'K_exit=0' FBPostDPOldChecksOr2039Type.status.txt)
(cd "$HD";sha256sum -c FORMER-HARD-ACCEPTED.sha256 >/dev/null;grep -Fx 'K_exit=0' FBFormerHardNumeric2039.status.txt;grep -Fx 'K_exit=0' FBFormerHardBridge2039.status.txt;grep -Fx 'K_exit=0' FBFormerHardBridge2039Type.status.txt)
(cd "$FL";sha256sum -c FORMER-FLOW-ACCEPTED.sha256 >/dev/null;grep -Fx 'K_exit=0' FBFormerFlowNumeric2039.status.txt;grep -Fx 'K_exit=0' FBFormerFlowBridge2039.status.txt;grep -Fx 'K_exit=0' FBFormerFlowBridge2039Type.status.txt)
check "$GRID/FinitePostDPDirectGridShards2039.olean" bd96d461e362eb52fc66408fdc5041a830b97abe419c97b633c2cf01ce1ebeb8
check "$GRID/FinitePostDPWidthShardData2039.olean" 340e05ef6dba665a81e410764a4e114146dabfbd28450e605bf16ecb9094a219
check "$OLD/FinitePostDPOldArithmetic2039.olean" a8ce5afbd185d53b5ffd42148418a1eba3f37da9e66043b123060b8088e61368
check "$PF/FBFAFormerOldPrefix2039.olean" 826a8864d19505f4bbc8eaa8ed4fe54abe5cb53b8529f0ec2189879a72dee189
check "$PRE/FinitePostDPOneWidthChunk2039.olean" "$ONE_SHA"
(cd "$GRID";sha256sum -c FINITE-POST-DP-WIDTH-ACCEPTED.sha256 >/dev/null;grep -Fx 'K_exit=0' FinitePostDPDirectGridShards2039.status.txt)
(cd "$OLD";sha256sum -c FINITE-POST-DP-OLD-KEEP-DONE1161-ACCEPTED.sha256 >/dev/null;grep -Fx 'K_exit=0' FinitePostDPOldArithmetic2039.status.txt)
(cd "$PF";sha256sum -c FORMER-OLD-PREFIX-ACCEPTED.sha256 >/dev/null;grep -Fx 'K_exit=0' FBFAFormerOldPrefix2039.status.txt;grep -Fx 'K_exit=0' FBFAFormerOldPrefix2039Type.status.txt)
(cd "$PRE";sha256sum -c ONE-WIDTH-PREDECESSORS-ACCEPTED.sha256 >/dev/null;grep -Fx 'strict_exit=0' FinitePostDPOneWidthChunk2039.status.txt;grep -Fx 'K_exit=0' FinitePostDPOneWidthChunk2039.status.txt)
check "$PRE/FAWidth13x21DPData2039.olean" "$DATA_SHA"
check "$PRE/FAWidth13x21Certificate2039.olean" "$CERT_SHA"
check "$WC/FBFAFormerOldWidthConsumer2039.olean" cf0652c478caaa7ed37c3b7027328cae7f7abc7245ee8f4c1247f33333b076d7
check "$WM/FBFAWidthProofMetadata2039.olean" 067f86f05057a8fceb25b5e94607f564584200ab8ea875a654321d6da2c0c877
check "$PO/FinitePostDPGridPaidChecksOr2039.olean" 3b9a102b8e2565036edd04b2802f012ac54ae6b27ed15817a34f33eea0c7a129
(cd "$PRE";grep -Fx 'K_exit=0' FAWidth13x21DPData2039.status.txt;grep -Fx 'K_exit=0' FAWidth13x21Certificate2039.status.txt)
(cd "$WC";sha256sum -c FORMER-WIDTH-CONSUMER-ACCEPTED.sha256 >/dev/null;grep -Fx 'K_exit=0' FBFAFormerOldWidthConsumer2039.status.txt;grep -Fx 'K_exit=0' FBFAFormerOldWidthConsumer2039Type.status.txt)
(cd "$WM";sha256sum -c FORMER-WIDTH-METADATA-ACCEPTED.sha256 >/dev/null;grep -Fx 'K_exit=0' FBFAWidthProofMetadata2039.status.txt;grep -Fx 'K_exit=0' FBFAWidthProofMetadata2039Type.status.txt)
(cd "$PO";sha256sum -c GRID-PAID-OR-ACCEPTED.sha256 >/dev/null;grep -Fx 'K_exit=0' FinitePostDPGridPaidChecksOr2039.status.txt;grep -Fx 'K_exit=0' FinitePostDPGridPaidChecksOrTypeAudit2039.status.txt)
M=FBFAExactWidthProofRecords2039
check "$D/$M.lean" 773db77dc9ee907d1a05f1854008faa9fe1a00ca48cd6aaa14d3ba889d2818e7
check "$D/${M}Type.lean" 63d62f30887b36efdc7baf0fe1cee3122d3d39ba377f6b9a17993cb15bec7a31
mkdir "$W";W=$(cd "$W" && pwd)
cp "$D/$M.lean" "$D/${M}Type.lean" "$W/"
sha256sum "$PURE/FiniteRankEnumeration2039.olean" "$BR/FinitePostDPEnumeration2039.olean" "$F/SelectedActualFiniteCore2039.olean" "$FD/FiniteDispatch2039.olean" "$EP/FinitePostDPExecutableArithmetic2039.olean" "$XC/FinitePostDPExecutableBridge2039.olean" "$CS/FBPostDPOldScopeProjection2039.olean" "$OR/FBPostDPOldChecksOr2039.olean" "$HD/FBFormerHardBridge2039.olean" "$FL/FBFormerFlowBridge2039.olean" "$GRID/FinitePostDPDirectGridShards2039.olean" "$GRID/FinitePostDPWidthShardData2039.olean" "$OLD/FinitePostDPOldArithmetic2039.olean" "$PF/FBFAFormerOldPrefix2039.olean" "$PRE/FinitePostDPOneWidthChunk2039.olean" "$PRE/FAWidth13x21DPData2039.olean" "$PRE/FAWidth13x21Certificate2039.olean" "$WC/FBFAFormerOldWidthConsumer2039.olean" "$WM/FBFAWidthProofMetadata2039.olean" "$PO/FinitePostDPGridPaidChecksOr2039.olean" > "$W/accepted-parent-direct.sha256"
exec 9>"$R/h3-dot-lean.lock";flock -n 9 || { echo 'shared lock busy; no proof started';exit 5; }
begin=$SECONDS
mem=$(awk '/^MemAvailable:/{print $2}' /proc/meminfo)
[[ $mem -ge 5700000 ]] || { echo "Insufficient memory $mem; no proof started";exit 5; }
cap=3850;if [[ $mem -ge 6710887 ]];then cap=4500;fi;if [[ $mem -ge 6815744 ]];then cap=4800;fi
printf 'mem_available_kib=%s\nlean_cap_mib=%s\n' "$mem" "$cap" > "$W/resource-gate.txt"
cd "$B";source env65.sh;export LEAN_PATH="$W:$R/h3-dot-base-recovery/base/old/math-full:$LEAN_PATH" MIMALLOC_PURGE_DELAY=0
cd "$W";ulimit -s 262144
export LEAN_PATH="$W:$PO:$WM:$WC:$PRE:$PF:$GRID:$OLD:$HD:$FL:$OR:$CS:$XC:$EP:$PURE:$BR:$FD:$SY:$DC:$DB:$A:$F:$LEAN_PATH"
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
sha256sum *.lean *.olean *.strict.log *.independent.kernel *.status.txt resource-gate.txt accepted-parent-direct.sha256 > "FORMER-WIDTH-${PHASE^^}-ACCEPTED.sha256"
printf 'ALL REQUESTED STRICT/TYPE/K PASS elapsed=%s\n' "$((SECONDS-begin))"
