#!/bin/bash
# SOURCE ONLY exact unseen scalar batch (2+2+3), reuse prior actual 71-donor data object. No old Row.check or index0.
# Parent-ordered shared lock slot, each source strict/K, stop first failure preserve prior object.
set -euo pipefail
R=${H3_RESTORE_WORKSPACE:-$(cd "$(dirname "$0")/../.." && pwd)};D=$R/h3-dot-dp-coverage2039;S=$D/fa-selected-fast1451-unseen-seven-source2039-v1;C=$R/h3-dot-integration-candidates;B=$R/h3-dot-base-recovery/base/v;V=$R/h3-dot-integration-verified
[[ $# -eq 3 && ! -e "$1" && "$3" == parent-approved-this-exact-new-scalar-batch ]] || { echo 'usage freshW batch-number explicit-authorization-token';exit 5; };W=$1;BATCH=$2
case "$BATCH" in 1) SUF=01;; 2) SUF=02;; 3) SUF=03;; *) echo 'unknown exact batch';exit 5;;esac
MAIN=FASelectedFast1451UnseenBatch${SUF}Paid2039;TYPE=FASelectedFast1451UnseenBatch${SUF}PaidTypeAudit2039
PILOT=$V/fa-selected-fast1451-pilot109-paid-2039-v1
PRIOR=$PILOT/accepted-selected-stages.json
PRIORHASH=d271f5749fb6fc439bb11f2edaa2984c92adadc5541a03c970a410545a54d29f
FASTHASH=d7ee366ab6fdb521beda5b4af6a8d10fd5ef7a46393d221b0d0ab828f9154d07
PILOTHASH=345892a6e70ab8a20f4fe7ee2ebea9000886da30bfd4f69a14481e42cbd7820f
(cd "$PILOT";printf '%s  %s\n' "$PILOTHASH" 'FAST-PILOT109-PAID-ACCEPTED.sha256' 'f8a825159285f1c52275e1572b9dfcac3c5eda9e960b6309889dd054ff088a7d' 'FASelectedFast1451Pilot109Paid2039.olean' | sha256sum -c -;sha256sum -c FAST-PILOT109-PAID-ACCEPTED.sha256 >/dev/null;for M in FASelectedFast1451Pilot109Paid2039 FASelectedFast1451Pilot109PaidTypeAudit2039;do grep -Fx 'strict_exit=0' "$M.status.txt";grep -Fx 'K_exit=0' "$M.status.txt";done)
DIRECT=$V/fa-direct-delta-selected-stage001-2039-v1;FAST=$V/fa-fast-aggregate-selected-stage001-2039-v1
PURE=$V/finite-postDP-enumeration-2039-v1;BR=$V/finite-postDP-enumeration-2039-v3;EP=$V/finite-postDP-executable-core-2039-v1;XC=$V/finite-postDP-executable-core-2039-v3;WIDTH=$V/finite-postDP-width-grid-2039-v1;OLD=$V/finite-postDP-old-keep-done1161-2039-v1;PAID=$V/finite-postDP-grid-paid-or-2039-v1;GEN=$V/finite-postDP-generic-producer-adapter-2039-v1
F=$V/selected-finite-core-2039-v1;A=$V/selected-DP29-stage-A2039-v1;DB=$V/selected-DP29-stage-B2039-v1;DC=$V/selected-DP29-stage-C2039-v1;SY=$V/selected-DP29-symbolic-2039-v1;FD=$V/finite-dispatch-2039-v1
(cd "$PURE";sha256sum -c FINITE-RANK-ENUMERATION-ACCEPTED.sha256 >/dev/null;grep -Fx 'K_exit=0' FiniteRankEnumeration2039.status.txt)
(cd "$BR";sha256sum -c FINITE-POST-DP-ENUMERATION-ACCEPTED.sha256 >/dev/null;grep -Fx 'K_exit=0' FinitePostDPEnumeration2039.status.txt;grep -Fx 'K_exit=0' FinitePostDPEnumerationTypeAudit.status.txt)
(cd "$F";sha256sum -c SELECTED-ACTUAL-FINITE-CORE.sha256 >/dev/null;sha256sum -c FAGuard2039.SHA256SUMS >/dev/null;sha256sum -c FinitePortNarrow2039.SHA256SUMS >/dev/null;grep -Fx 'K_exit=0' selected-core.accepted-status.txt;grep -Fx 'K_exit=0' FAGuard2039.status.txt;grep -Fx 'K_exit=0' FinitePortNarrow2039.status.txt)
for tag in A B C;do case "$tag" in A) X=$A;;B) X=$DB;;C) X=$DC;;esac;(cd "$X";sha256sum -c "DP-STAGE-$tag-ACCEPTED.sha256" >/dev/null;grep -Fx 'strict_exit=0' stage.status.txt;grep -Fx 'K_exit=0' stage.status.txt;grep -Fx 'import_audit_K_exit=0' stage.status.txt);done
(cd "$SY";sha256sum -c DP29-SELECTED-SYMBOLIC-ACCEPTED.sha256 >/dev/null;for M in FBDP29TrimSelectedSymbolic2039 FAFB_DP29SpecializeSelectedSymbolic2039 DP29SymbolicTypeAudit;do grep -Fx 'K_exit=0' "$M.status.txt";done)
(cd "$FD";sha256sum -c FINITE-DISPATCH-ACCEPTED.sha256 >/dev/null;grep -Fx 'K_exit=0' FiniteDispatch2039.status.txt)
(cd "$EP";sha256sum -c FinitePostDPExecutableArithmetic2039.ACCEPTED.sha256 >/dev/null;grep -Fx 'strict_exit=0' FinitePostDPExecutableArithmetic2039.status.txt;grep -Fx 'K_exit=0' FinitePostDPExecutableArithmetic2039.status.txt)
(cd "$XC";sha256sum -c FINITE-POST-DP-EXECUTABLE-CORE-ACCEPTED.sha256 >/dev/null;grep -Fx 'K_exit=0' FinitePostDPExecutableBridge2039.status.txt;grep -Fx 'K_exit=0' FinitePostDPExecutableTypeAudit2039.status.txt)
(cd "$WIDTH";sha256sum -c FINITE-POST-DP-WIDTH-ACCEPTED.sha256 >/dev/null;for M in FinitePostDPWidthShardData2039 FinitePostDPDirectGridShards2039 FinitePostDPDirectGridTypeAudit2039;do grep -Fx 'K_exit=0' "$M.status.txt";done)
(cd "$OLD";sha256sum -c FINITE-POST-DP-OLD-KEEP-DONE1161-ACCEPTED.sha256 >/dev/null;for M in FinitePostDPOldArithmetic2039 FinitePostDPDone1161Consumer2039 FinitePostDPOldKeepTypeAudit2039;do grep -Fx 'K_exit=0' "$M.status.txt";done)
(cd "$PAID";printf '%s  GRID-PAID-OR-ACCEPTED.sha256\n' 'b0c07df26b41605f37e489bb058fe2fd3054519090ac35972906f1e1dc2d0664' | sha256sum -c -;sha256sum -c GRID-PAID-OR-ACCEPTED.sha256 >/dev/null;for M in FinitePostDPGridPaidChecksOr2039 FinitePostDPGridPaidChecksOrTypeAudit2039;do grep -Fx 'K_exit=0' "$M.status.txt";done)
(cd "$GEN";printf '%s  GENERIC-PRODUCER-ADAPTER-ACCEPTED.sha256\n' '38eca2f539b6838083063d816fd7670ef262350a9787dd183bde001fb97ab188' | sha256sum -c -;sha256sum -c GENERIC-PRODUCER-ADAPTER-ACCEPTED.sha256 >/dev/null;grep -Fx 'K_exit=0' FinitePostDPGenericGridProducer2039.status.txt;grep -Fx 'K_exit=0' FinitePostDPGenericGridProducerTypeAudit2039.status.txt)
(cd "$DIRECT";printf '%s  UNIFORM-STAGE-ACCEPTED.sha256\n' '18544836c7c7d6bf28cab38ce5b3758475b9ee2155629b6333ea33c44210a879' | sha256sum -c -;sha256sum -c UNIFORM-STAGE-ACCEPTED.sha256 >/dev/null;for ST in strict_exit=0 K_exit=0 exact_type_exit=0 exact_type_K_exit=0 raw_identity_exit=0;do grep -Fx "$ST" stage.status.txt;done)
(cd "$FAST";printf '%s  UNIFORM-STAGE-ACCEPTED.sha256\n' "$FASTHASH" | sha256sum -c -;sha256sum -c UNIFORM-STAGE-ACCEPTED.sha256 >/dev/null;for ST in strict_exit=0 K_exit=0 exact_type_exit=0 exact_type_K_exit=0 raw_identity_exit=0;do grep -Fx "$ST" stage.status.txt;done;test "$(wc -l < expected-new.txt)" -eq 62;test "$(wc -l < generated-extras.txt)" -eq 0;test -f SelectedActualFAFastAggregateStage0012039.olean)
(cd "$R/h3-dot-fa-lead";printf '%s  %s\n' '6fbba125f29bcff7d9df8329a7a5c039b7586da6d07086c6afa7abea8581e69d' 'FAScalarFast1451OnePilotV22039.lean' '66f5b1fe0321e0ecbb2beb8e048a531feb5ac6edb18aa025a152a878aa794d5e' 'scalar-shards-v2/FAScalarBool1451Rows0001N008V22039.lean' '29d08d78ee85ea5b78bfe1e5f04598d7982b4a3d471848483fa02ec4d0e710da' 'scalar-shards-v2/FAScalarBool1451Rows0001N008V22039.manifest.json' | sha256sum -c -)
(cd "$S";sha256sum -c FAST-UNSEEN-SEVEN-SOURCE.sha256)
SELECTED_PATHS=$(python - "$R" "$PRIOR" "$PRIORHASH" <<'PYVERIFY'
from pathlib import Path
import json,hashlib,sys
R=Path(sys.argv[1]).resolve();p=Path(sys.argv[2]);h=sys.argv[3];sha=lambda b:hashlib.sha256(b).hexdigest();assert sha(p.read_bytes())==h;records=json.loads(p.read_text());assert len(records)==5
paths=[];own=0;accepted=[]
def verify(dir,name,digest):
 m=dir/name;assert sha(m.read_bytes())==digest;rows={}
 for line in m.read_text().splitlines():
  hh,n=line.split('  ',1);f=(dir/n).resolve();assert f.is_relative_to(dir.resolve()) and n not in rows;assert sha(f.read_bytes())==hh;rows[n]=hh
 return rows
for i,x in enumerate(records,1):
 W=(R/x['dir']).resolve();assert W.is_relative_to(R);m=verify(W,x['manifest'],x['manifest_sha256']);assert x['module']==f'SelectedActualFAUniformStage{i:03}2039';assert x['module']+'.olean' in m;assert set((W/'stage.status.txt').read_text().splitlines())=={'strict_exit=0','K_exit=0','exact_type_exit=0','exact_type_K_exit=0','raw_identity_exit=0'};own+=len((W/'expected-new.txt').read_text().splitlines())+len((W/'generated-extras.txt').read_text().splitlines());paths.append(str(W));accepted=json.loads((W/'RUN-PLAN.json').read_text())['accepted_imports']
assert own==966
for x in accepted:
 W=(R/x['dir']).resolve();assert W.is_relative_to(R);m=verify(W,x['manifest'],x['manifest_sha256']);assert x['module']+'.olean' in m;paths.append(str(W))
print(':'.join(dict.fromkeys(reversed(paths))))
PYVERIFY
)
exec 9>"$R/h3-dot-lean.lock";flock -n 9 || { echo lock_busy_no_run;exit 5; };mem=$(awk '/^MemAvailable:/{print $2}' /proc/meminfo);[[ $mem -ge 6815744 ]] || { echo insufficient_mem_no_run;exit 5; };free=$(df -PB1 "$R" | awk 'NR==2{print $4}');[[ $free -ge 1717986918 ]] || { echo disk_floor_no_run;exit 5; }
mkdir "$W";W=$(cd "$W" && pwd);cp "$S/$MAIN.lean" "$S/$TYPE.lean" "$S/FAST-UNSEEN-SEVEN-PLAN.json" "$S/FAST-UNSEEN-SEVEN-SOURCE.sha256" "$W/";printf '%s  %s\n' "$PILOTHASH" FAST-PILOT109-PAID-ACCEPTED.sha256 > "$W/accepted-pilot-stage.sha256";printf '%s  UNIFORM-STAGE-ACCEPTED.sha256\n' "$FASTHASH" > "$W/accepted-fast-stage.sha256";cp "$PRIOR" "$W/accepted-selected-stages.json";printf '%s  accepted-selected-stages.json\n' "$PRIORHASH" > "$W/accepted-selected-stages.sha256";printf '%s\n' "$BATCH" > "$W/selected-batch.txt"
printf 'mem_available_kib=%s\nlean_cap_mib=4800\nfree_disk_bytes=%s\n' "$mem" "$free" > "$W/resource-gate.txt"
cd "$B";source env65.sh;export LEAN_PATH="$W:$PILOT:$FAST:$DIRECT:$SELECTED_PATHS:$GEN:$PAID:$OLD:$WIDTH:$XC:$EP:$PURE:$BR:$FD:$SY:$DC:$DB:$A:$F:$R/h3-dot-base-recovery/base/old/math-full:$LEAN_PATH" MIMALLOC_PURGE_DELAY=0
cd "$W";ulimit -s 262144;opts=(--load-dynlib="$ROOT65/runtime/n.so" -j1 -M4800 -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000)
for M in "$MAIN" "$TYPE";do
 set +e;python "$C/run_monitored.py" 90 lean "${opts[@]}" -o "$M.olean" "$M.lean" > "$M.strict.log" 2>&1;s=$?;k=not_run
 if [[ $s == 0 ]];then python "$C/run_monitored.py" 90 leanchecker -v "$M" > "$M.independent.kernel" 2>&1;k=$?;fi
 set -e;printf 'strict_exit=%s\nK_exit=%s\n' "$s" "$k" > "$M.status.txt";cat "$M.status.txt";tail -30 "$M.strict.log"
 [[ $s == 0 && $k == 0 ]] || { echo 'stop first actual issue; preserve prior module evidence; no .all evaluation';exit 6; };grep -Fx "replaying $M" "$M.independent.kernel"
 python - "$M" <<'PY'
import re,sys
from pathlib import Path
m=sys.argv[1];src=Path(m+'.lean').read_text();log=Path(m+'.strict.log').read_text();rows=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',log);none=log.count('does not depend on any axioms');assert len(rows)+none==src.count('#print axioms')
for r in rows:assert {x.strip() for x in r.split(',') if x.strip()}<={'propext','Classical.choice','Quot.sound'}
print('AXIOM AUDIT PASS',m,len(rows)+none)
PY
 sha256sum "$M.lean" "$M.olean" "$M.strict.log" "$M.independent.kernel" "$M.status.txt" > "$M.ACCEPTED.sha256"
done
python - <<'PY'
from pathlib import Path
import hashlib
p=Path('FAST-UNSEEN-BATCH-PAID-ACCEPTED.sha256');assert not p.exists();paths=sorted(f for f in Path('.').rglob('*') if f.is_file());assert p not in paths;rows=[(hashlib.sha256(f.read_bytes()).hexdigest(),str(f)) for f in paths]
with p.open('x') as out:out.write(''.join(f'{h}  {n}\n' for h,n in rows))
assert all(hashlib.sha256(Path(n).read_bytes()).hexdigest()==h for h,n in rows)
print('EXACT UNSEEN FAST BATCH OLD VALID PAID ACTUAL TYPE/K PASS; no old checker or prior row/width')
PY
