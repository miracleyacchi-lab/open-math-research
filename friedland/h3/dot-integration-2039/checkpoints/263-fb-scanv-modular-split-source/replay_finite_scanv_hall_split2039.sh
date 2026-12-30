#!/bin/bash
# SOURCE ONLY modular exact ScanV equality -> Hall gate -> actual Hall old checker; no mathematical body changes.
# Separate phases, only run on parent slot approval; no table evaluation.
# No global enumeration, candidate table, original full-root import or recompilation of accepted parents.
set -euo pipefail
R=${H3_RESTORE_WORKSPACE:-$(cd "$(dirname "$0")/../.." && pwd)}
D=$R/h3-dot-dp-coverage2039;S=$D/scanv-split-source2039-v1;V=$R/h3-dot-integration-verified;C=$R/h3-dot-integration-candidates;B=$R/h3-dot-base-recovery/base/v
[[ $# -ge 2 && ! -e "$1" && ( ( "$2" == eq && $# -eq 2 ) || ( "$2" == gate && $# -eq 4 ) || ( "$2" == hall && $# -eq 6 ) ) ]] || { echo 'usage: freshW eq | freshW gate accepted-eq-dir eq-accepted-manifest-sha | freshW hall accepted-eq-dir eq-manifest-sha accepted-gate-dir gate-manifest-sha';exit 5; }; W=$1;PHASE=$2
if [[ $PHASE != eq ]];then EQ=$(cd "$3" && pwd);EQ_MANIFEST_SHA=$4;fi
if [[ $PHASE == hall ]];then GATE=$(cd "$5" && pwd);GATE_MANIFEST_SHA=$6;fi
LIT=$R/h3-dot-fb-window;OLD=$V/finite-postDP-old-keep-done1161-2039-v1
PURE=$V/finite-postDP-enumeration-2039-v1;BR=$V/finite-postDP-enumeration-2039-v3;EP=$V/finite-postDP-executable-core-2039-v1;XC=$V/finite-postDP-executable-core-2039-v3
F=$V/selected-finite-core-2039-v1;A=$V/selected-DP29-stage-A2039-v1;DB=$V/selected-DP29-stage-B2039-v1;DC=$V/selected-DP29-stage-C2039-v1;SY=$V/selected-DP29-symbolic-2039-v1;FD=$V/finite-dispatch-2039-v1
(cd "$PURE";sha256sum -c FINITE-RANK-ENUMERATION-ACCEPTED.sha256 >/dev/null;printf '%s  FiniteRankEnumeration2039.olean\n' '909cd2d6de1fb37062114da5566e1c2e92e43a43b3ece60a825b4f32cb9dd386' | sha256sum -c -;grep -Fx 'K_exit=0' FiniteRankEnumeration2039.status.txt)
(cd "$BR";sha256sum -c FINITE-POST-DP-ENUMERATION-ACCEPTED.sha256 >/dev/null;printf '%s  FinitePostDPEnumeration2039.olean\n' 'ce1e7c61b394cb444a3480d5b55b28c94e1ff93656c20f68073b7c0c190d2a42' | sha256sum -c -;grep -Fx 'K_exit=0' FinitePostDPEnumeration2039.status.txt;grep -Fx 'K_exit=0' FinitePostDPEnumerationTypeAudit.status.txt)
(cd "$F";sha256sum -c SELECTED-ACTUAL-FINITE-CORE.sha256 >/dev/null;sha256sum -c FAGuard2039.SHA256SUMS >/dev/null;sha256sum -c FinitePortNarrow2039.SHA256SUMS >/dev/null;grep -Fx 'K_exit=0' selected-core.accepted-status.txt;grep -Fx 'K_exit=0' FAGuard2039.status.txt;grep -Fx 'K_exit=0' FinitePortNarrow2039.status.txt)
for s in A B C;do case "$s" in A) X=$A;;B) X=$DB;;C) X=$DC;;esac;(cd "$X";sha256sum -c "DP-STAGE-$s-ACCEPTED.sha256" >/dev/null;grep -Fx 'strict_exit=0' stage.status.txt;grep -Fx 'K_exit=0' stage.status.txt;grep -Fx 'import_audit_exit=0' stage.status.txt;grep -Fx 'import_audit_K_exit=0' stage.status.txt);done
(cd "$SY";sha256sum -c DP29-SELECTED-SYMBOLIC-ACCEPTED.sha256 >/dev/null;for m in FBDP29TrimSelectedSymbolic2039 FAFB_DP29SpecializeSelectedSymbolic2039 DP29SymbolicTypeAudit;do grep -Fx 'K_exit=0' "$m.status.txt";done)
(cd "$FD";sha256sum -c FINITE-DISPATCH-ACCEPTED.sha256 >/dev/null;grep -Fx 'K_exit=0' FiniteDispatch2039.status.txt)
(cd "$EP";sha256sum -c FinitePostDPExecutableArithmetic2039.ACCEPTED.sha256 >/dev/null;printf '%s  FinitePostDPExecutableArithmetic2039.olean\n' 'e33933508b9f5e97f3c149d9cf8572431a16c6a8145bae00b27d99679db5266a' | sha256sum -c -;grep -Fx 'strict_exit=0' FinitePostDPExecutableArithmetic2039.status.txt;grep -Fx 'K_exit=0' FinitePostDPExecutableArithmetic2039.status.txt)
(cd "$XC";sha256sum -c FINITE-POST-DP-EXECUTABLE-CORE-ACCEPTED.sha256 >/dev/null;printf '%s  FinitePostDPExecutableBridge2039.olean\n' 'f367ec9f5ebfa923f8bf98091e1967d74e47de4280878dba484b9a3bc01e2a88' | sha256sum -c -;grep -Fx 'strict_exit=0' FinitePostDPExecutableBridge2039.status.txt;grep -Fx 'K_exit=0' FinitePostDPExecutableBridge2039.status.txt;grep -Fx 'K_exit=0' FinitePostDPExecutableTypeAudit2039.status.txt)
(cd "$D";sha256sum -c SCANV-HALL-SOURCE.sha256);(cd "$S";sha256sum -c SPLIT-SOURCE.sha256)
(cd "$OLD";sha256sum -c FINITE-POST-DP-OLD-KEEP-DONE1161-ACCEPTED.sha256 >/dev/null;printf '%s  FinitePostDPDone1161Consumer2039.olean\n' '33aad98b487eb1b2c855c9f3650373adb4c5a2c78f2dc3d0ada151004a005c35' | sha256sum -c -;grep -Fx 'K_exit=0' FinitePostDPDone1161Consumer2039.status.txt;grep -Fx 'K_exit=0' FinitePostDPOldKeepTypeAudit2039.status.txt)
if [[ $PHASE != eq ]];then
 (cd "$EQ";printf '%s  FINITE-POST-DP-EQ-ACCEPTED.sha256\n' "$EQ_MANIFEST_SHA" | sha256sum -c -;sha256sum -c FINITE-POST-DP-EQ-ACCEPTED.sha256 >/dev/null;for M in FinitePostDPScanVNumeric2039 FinitePostDPScanVEquality2039 FinitePostDPScanVEqualityTypeAudit2039;do grep -Fx 'K_exit=0' "$M.status.txt";done)
fi
if [[ $PHASE == hall ]];then
 (cd "$GATE";printf '%s  FINITE-POST-DP-GATE-ACCEPTED.sha256\n' "$GATE_MANIFEST_SHA" | sha256sum -c -;sha256sum -c FINITE-POST-DP-GATE-ACCEPTED.sha256 >/dev/null;grep -Fx 'K_exit=0' FinitePostDPScanVBridge2039.status.txt;grep -Fx 'K_exit=0' FinitePostDPScanVTypeAudit2039.status.txt)
 (cd "$LIT";sha256sum -c "$D/HALL-ACCEPTED-LOCAL-INPUTS.sha256" >/dev/null;grep -Fx 'replaying FBAutoHallRows' FBAutoHallRows.kernel.log;grep -Fx 'replaying FBAutoDone1161' FBAutoDone1161.kernel.log)
fi
mkdir "$W";W=$(cd "$W" && pwd)
if [[ $PHASE == eq ]];then
 cp "$D/FinitePostDPScanVNumeric2039.lean" "$S/FinitePostDPScanVEquality2039.lean" "$S/FinitePostDPScanVEqualityTypeAudit2039.lean" "$W/"
 mods=(FinitePostDPScanVNumeric2039 FinitePostDPScanVEquality2039 FinitePostDPScanVEqualityTypeAudit2039)
elif [[ $PHASE == gate ]];then
 cp "$S/FinitePostDPScanVBridge2039-v3-from-equality.lean" "$W/FinitePostDPScanVBridge2039.lean"
 cp "$D/FinitePostDPScanVTypeAudit2039.lean" "$W/"
 mods=(FinitePostDPScanVBridge2039 FinitePostDPScanVTypeAudit2039)
else
 cp "$D/FinitePostDPAutoHallOldCheck2039-v2-explicit-source.lean" "$W/FinitePostDPAutoHallOldCheck2039.lean"
 cp "$D/FinitePostDPAutoHallOldCheckTypeAudit2039.lean" "$W/"
 cp "$D/HALL-ACCEPTED-LOCAL-INPUTS.sha256" "$D/HALL-ACCEPTED-LOCAL-INPUTS.json" "$W/"
 mods=(FinitePostDPAutoHallOldCheck2039 FinitePostDPAutoHallOldCheckTypeAudit2039)
fi
cp "$D/SCANV-HALL-SOURCE.sha256" "$S/SPLIT-SOURCE.sha256" "$S/SPLIT-PLAN.json" "$W/"
printf '%s  %s\n' '909cd2d6de1fb37062114da5566e1c2e92e43a43b3ece60a825b4f32cb9dd386' "${PURE#$R/}/FiniteRankEnumeration2039.olean" 'ce1e7c61b394cb444a3480d5b55b28c94e1ff93656c20f68073b7c0c190d2a42' "${BR#$R/}/FinitePostDPEnumeration2039.olean" 'e33933508b9f5e97f3c149d9cf8572431a16c6a8145bae00b27d99679db5266a' "${EP#$R/}/FinitePostDPExecutableArithmetic2039.olean" 'f367ec9f5ebfa923f8bf98091e1967d74e47de4280878dba484b9a3bc01e2a88' "${XC#$R/}/FinitePostDPExecutableBridge2039.olean" > "$W/accepted-parents.relative.sha256"
printf '%s  %s\n' '33aad98b487eb1b2c855c9f3650373adb4c5a2c78f2dc3d0ada151004a005c35' "${OLD#$R/}/FinitePostDPDone1161Consumer2039.olean" >> "$W/accepted-parents.relative.sha256"
if [[ $PHASE != eq ]];then printf '%s  %s\n' "$EQ_MANIFEST_SHA" "${EQ#$R/}/FINITE-POST-DP-EQ-ACCEPTED.sha256" >> "$W/accepted-parents.relative.sha256";fi
if [[ $PHASE == hall ]];then printf '%s  %s\n' "$GATE_MANIFEST_SHA" "${GATE#$R/}/FINITE-POST-DP-GATE-ACCEPTED.sha256" >> "$W/accepted-parents.relative.sha256";fi
exec 9>"$R/h3-dot-lean.lock";flock -n 9 || { echo 'lock busy; no run';exit 5; }
free=$(df -PB1 "$R" | awk 'NR==2{print $4}');[[ $free -ge 1614807040 ]] || { echo disk_floor_no_run;exit 5; };mem=$(awk '/^MemAvailable:/{print $2}' /proc/meminfo);[[ $mem -ge 4718592 ]] || { echo "Insufficient memory $mem; no attempt";exit 5; }
if [[ $PHASE == hall && $mem -lt 6815744 ]];then echo 'combined Hall/DP import gate not met; no run';exit 5;fi
cap=3350;if [[ $mem -ge 5767168 ]];then cap=4000;fi;if [[ $mem -ge 6710887 ]];then cap=4500;fi;if [[ $mem -ge 6815744 ]];then cap=4800;fi
printf 'mem_available_kib=%s\nlean_cap_mib=%s\nfree_disk_bytes=%s\n' "$mem" "$cap" "$free" > "$W/resource-gate.txt"
cd "$B";source env65.sh;export LEAN_PATH="$W:$R/h3-dot-base-recovery/base/old/math-full:$LEAN_PATH" MIMALLOC_PURGE_DELAY=0
cd "$W";ulimit -s 262144
export LEAN_PATH="$W:$OLD:$XC:$EP:$PURE:$BR:$FD:$SY:$DC:$DB:$A:$F:$LEAN_PATH"
if [[ $PHASE == gate ]];then export LEAN_PATH="$W:$EQ:$LEAN_PATH";fi
if [[ $PHASE == hall ]];then export LEAN_PATH="$W:$GATE:$EQ:$LIT:$LEAN_PATH";fi
opts=(--load-dynlib="$ROOT65/runtime/n.so" -j1 -M"$cap" -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000)
for M in "${mods[@]}";do
 set +e
 python "$C/run_monitored.py" 35 lean "${opts[@]}" -o "$M.olean" "$M.lean" > "$M.strict.log" 2>&1
 s=$?;k=not_run
 if [[ $s -eq 0 ]];then python "$C/run_monitored.py" 35 leanchecker -v "$M" > "$M.independent.kernel" 2>&1;k=$?;fi
 set -e
 printf 'strict_exit=%s\nK_exit=%s\n' "$s" "$k" > "$M.status.txt";cat "$M.status.txt";cat "$M.strict.log"
 [[ $s == 0 && $k == 0 ]] || exit 6
 grep -Fx "replaying $M" "$M.independent.kernel"
 sha256sum "$M.lean" "$M.olean" "$M.strict.log" "$M.independent.kernel" "$M.status.txt" > "$M.ACCEPTED.sha256"
done
python3 - <<'PY'
import re
from pathlib import Path
for f in sorted(str(p) for p in Path('.').glob('*.strict.log')):
 s=open(f).read();rows=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',s);none=s.count('does not depend on any axioms');target=open(f.replace('.strict.log','.lean')).read().count('#print axioms');assert len(rows)+none==target,(f,len(rows),none,target)
 for row in rows:assert {x.strip() for x in row.split(',') if x.strip()}<={'propext','Classical.choice','Quot.sound'},(f,row)
 print('AXIOM AUDIT PASS',f,target)
PY
python - "${PHASE^^}" <<'PYFINAL'
from pathlib import Path
import hashlib,sys
p=Path(f'FINITE-POST-DP-{sys.argv[1]}-ACCEPTED.sha256');assert not p.exists();paths=sorted(f for f in Path('.').iterdir() if f.is_file());assert p not in paths
rows=[(hashlib.sha256(f.read_bytes()).hexdigest(),f.name) for f in paths]
with p.open('x') as out:out.write(''.join(f'{h}  {n}\n' for h,n in rows))
assert all(hashlib.sha256(Path(n).read_bytes()).hexdigest()==h for h,n in rows)
print('EXPLICIT PHASE ACCEPTED MANIFEST',len(rows),'FILES; no self-inclusion')
PYFINAL
