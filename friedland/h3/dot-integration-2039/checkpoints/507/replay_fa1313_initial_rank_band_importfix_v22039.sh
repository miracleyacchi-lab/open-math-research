#!/bin/bash
# SOURCE ONLY exact two separate W13×13 rank band [85,92] or [104,109]. Does not revalidate earlier geometry rows or any other band/width.
# Parent-ordered shared lock slot, each source strict/K, stop first failure preserve prior object.
set -euo pipefail
R=${H3_RESTORE_WORKSPACE:-$(cd "$(dirname "$0")/../.." && pwd)};D=$R/h3-dot-dp-coverage2039;S=$D/fa1313-initial-band-importfix-source2039-v2;C=$R/h3-dot-integration-candidates;B=$R/h3-dot-base-recovery/base/v;V=$R/h3-dot-integration-verified
[[ $# -eq 3 && ! -e "$1" && "$3" == parent-approved-only-exact-fa1313-initial-importfix-v2 ]] || { echo 'usage freshW Initial-or-Middle explicit-authorization-token';exit 5; };W=$1;TAG=$2
case "$TAG" in Initial) ;; *) echo unknown_band;exit 5;;esac
MAIN=FASelected1313InitialRankBandV22039;TYPE=FASelected1313InitialRankBandTypeAuditV22039
PRIOR=$R/h3-dot-fa-graft2039/uniform-final-scalar-group-V16-all-five-accepted2039.json
PRIORHASH=d271f5749fb6fc439bb11f2edaa2984c92adadc5541a03c970a410545a54d29f
RANK=$V/finite-postDP-rank-band-proof-2039-v1
RANKHASH=61079e4b5ccfbfd76f89ddb4bc9efb8c5ef29a264c5ddde42d8c13aa18c48797
ONE=$V/fa-13x21-one-width-predecessors-2039-v1
P105=$V/fa1313-direct-fast105-paid-2039-v1
P106107=$V/fa1313-direct-fast106108-batch01-paid-2039-v1
P108=$V/fa1313-direct-fast106108-batch02-paid-2039-v1
DIRECTFAST=$V/fa-direct-fast-delta-selected-stage001-2039-v1
DIRECT=$V/fa-direct-delta-selected-stage001-2039-v1
FAST=$V/fa-fast-aggregate-selected-stage001-2039-v1
COLOR=$V/fa-color-delta-selected-stage001-2039-v1
OSCOPE=$V/former-old-scope-2039-v1;OOR=$V/former-old-or-2039-v1;HARD=$V/former-hard-2039-v1;FLOW=$V/former-flow-2039-v1;OPREFIX=$V/former-old-prefix-2039-v1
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
(cd "$ONE";printf '%s  %s\n' '7cd4ad8260904c49e1c714995eaa95b0ed7b31f0bcc8a58d170e2d5735b5315e' 'ONE-WIDTH-PREDECESSORS-ACCEPTED.sha256' | sha256sum -c -;sha256sum -c 'ONE-WIDTH-PREDECESSORS-ACCEPTED.sha256' >/dev/null;grep -Fx 'strict_exit=0' 'FAWidth13x21Certificate2039.status.txt';grep -Fx 'K_exit=0' 'FAWidth13x21Certificate2039.status.txt';grep -Fx 'strict_exit=0' 'FAWidth13x21DPData2039.status.txt';grep -Fx 'K_exit=0' 'FAWidth13x21DPData2039.status.txt';grep -Fx 'strict_exit=0' 'FAWidth13x21PredecessorTypeAudit2039.status.txt';grep -Fx 'K_exit=0' 'FAWidth13x21PredecessorTypeAudit2039.status.txt';grep -Fx 'strict_exit=0' 'FinitePostDPOneWidthChunk2039.status.txt';grep -Fx 'K_exit=0' 'FinitePostDPOneWidthChunk2039.status.txt';)
(cd "$P105";printf '%s  %s\n' '47a2165ab7c1c25d17ff0fde662c3ba9dacff31f69d889e4f9616837bdc57708' 'DIRECT-FAST105-PAID-ACCEPTED.sha256' | sha256sum -c -;sha256sum -c 'DIRECT-FAST105-PAID-ACCEPTED.sha256' >/dev/null;grep -Fx 'strict_exit=0' 'FASelected1313DirectFastRow105Paid2039.status.txt';grep -Fx 'K_exit=0' 'FASelected1313DirectFastRow105Paid2039.status.txt';grep -Fx 'strict_exit=0' 'FASelected1313DirectFastRow105PaidTypeAudit2039.status.txt';grep -Fx 'K_exit=0' 'FASelected1313DirectFastRow105PaidTypeAudit2039.status.txt';)
(cd "$P106107";printf '%s  %s\n' 'cebdf59c61db6eb77709d3f71eeb3ca5f8f3babfe6d8f50c79746afb6bab4549' 'DIRECT-FAST106108-BATCH-PAID-ACCEPTED.sha256' | sha256sum -c -;sha256sum -c 'DIRECT-FAST106108-BATCH-PAID-ACCEPTED.sha256' >/dev/null;grep -Fx 'strict_exit=0' 'FASelected1313DirectFast106108Batch01Paid2039.status.txt';grep -Fx 'K_exit=0' 'FASelected1313DirectFast106108Batch01Paid2039.status.txt';grep -Fx 'strict_exit=0' 'FASelected1313DirectFast106108Batch01PaidTypeAudit2039.status.txt';grep -Fx 'K_exit=0' 'FASelected1313DirectFast106108Batch01PaidTypeAudit2039.status.txt';)
(cd "$P108";printf '%s  %s\n' 'a27bdd1d1106dd99c4c1ee6a10586235cdb3631ffbe3e610fb1c76210cb76e8f' 'DIRECT-FAST106108-BATCH-PAID-ACCEPTED.sha256' | sha256sum -c -;sha256sum -c 'DIRECT-FAST106108-BATCH-PAID-ACCEPTED.sha256' >/dev/null;grep -Fx 'strict_exit=0' 'FASelected1313DirectFast106108Batch02Paid2039.status.txt';grep -Fx 'K_exit=0' 'FASelected1313DirectFast106108Batch02Paid2039.status.txt';grep -Fx 'strict_exit=0' 'FASelected1313DirectFast106108Batch02PaidTypeAudit2039.status.txt';grep -Fx 'K_exit=0' 'FASelected1313DirectFast106108Batch02PaidTypeAudit2039.status.txt';)
(cd "$DIRECTFAST";printf '%s  %s\n' 'e417cbae7e6bc43cc26962b78492a10a1920d97d456e98730ad732f68186b8b9' 'UNIFORM-STAGE-ACCEPTED.sha256' | sha256sum -c -;sha256sum -c 'UNIFORM-STAGE-ACCEPTED.sha256' >/dev/null;for ST in strict_exit=0 K_exit=0 exact_type_exit=0 exact_type_K_exit=0 raw_identity_exit=0;do grep -Fx "$ST" stage.status.txt;done;)
(cd "$DIRECT";printf '%s  %s\n' '18544836c7c7d6bf28cab38ce5b3758475b9ee2155629b6333ea33c44210a879' 'UNIFORM-STAGE-ACCEPTED.sha256' | sha256sum -c -;sha256sum -c 'UNIFORM-STAGE-ACCEPTED.sha256' >/dev/null;for ST in strict_exit=0 K_exit=0 exact_type_exit=0 exact_type_K_exit=0 raw_identity_exit=0;do grep -Fx "$ST" stage.status.txt;done;)
(cd "$FAST";printf '%s  %s\n' 'd7ee366ab6fdb521beda5b4af6a8d10fd5ef7a46393d221b0d0ab828f9154d07' 'UNIFORM-STAGE-ACCEPTED.sha256' | sha256sum -c -;sha256sum -c 'UNIFORM-STAGE-ACCEPTED.sha256' >/dev/null;for ST in strict_exit=0 K_exit=0 exact_type_exit=0 exact_type_K_exit=0 raw_identity_exit=0;do grep -Fx "$ST" stage.status.txt;done;)
(cd "$COLOR";printf '%s  %s\n' '9af9e9a37992f9d9b7592a4072fb509de8efb996828ebbef59a67d55696c0a16' 'UNIFORM-STAGE-ACCEPTED.sha256' | sha256sum -c -;sha256sum -c 'UNIFORM-STAGE-ACCEPTED.sha256' >/dev/null;for ST in strict_exit=0 K_exit=0 exact_type_exit=0 exact_type_K_exit=0 raw_identity_exit=0;do grep -Fx "$ST" stage.status.txt;done;)
(cd "$OSCOPE";printf '%s  %s\n' '57f38628004ff09601c0a2a4ec321cdfb03c825f3913d5fe4a92d1616cf6ec06' 'FORMER-OLD-SCOPE-ACCEPTED.sha256' | sha256sum -c -;sha256sum -c 'FORMER-OLD-SCOPE-ACCEPTED.sha256' >/dev/null;grep -Fx 'strict_exit=0' 'FBPostDPOldScopeProjection2039.status.txt';grep -Fx 'K_exit=0' 'FBPostDPOldScopeProjection2039.status.txt';grep -Fx 'strict_exit=0' 'FBPostDPOldScopeProjection2039Type.status.txt';grep -Fx 'K_exit=0' 'FBPostDPOldScopeProjection2039Type.status.txt';)
(cd "$OOR";printf '%s  %s\n' 'd1652dd31990eb7de94dc6d68f0945e669bab4188452e307a515d109b766d812' 'FORMER-OLD-OR-ACCEPTED.sha256' | sha256sum -c -;sha256sum -c 'FORMER-OLD-OR-ACCEPTED.sha256' >/dev/null;grep -Fx 'strict_exit=0' 'FBPostDPOldChecksOr2039.status.txt';grep -Fx 'K_exit=0' 'FBPostDPOldChecksOr2039.status.txt';grep -Fx 'strict_exit=0' 'FBPostDPOldChecksOr2039Type.status.txt';grep -Fx 'K_exit=0' 'FBPostDPOldChecksOr2039Type.status.txt';)
(cd "$HARD";printf '%s  %s\n' '1205717d3fb32cbf8a5cd85d2d88f83dd21fcf0c34e22ae2d48817cec2df0e2e' 'FORMER-HARD-ACCEPTED.sha256' | sha256sum -c -;sha256sum -c 'FORMER-HARD-ACCEPTED.sha256' >/dev/null;grep -Fx 'strict_exit=0' 'FBFormerHardBridge2039.status.txt';grep -Fx 'K_exit=0' 'FBFormerHardBridge2039.status.txt';grep -Fx 'strict_exit=0' 'FBFormerHardBridge2039Type.status.txt';grep -Fx 'K_exit=0' 'FBFormerHardBridge2039Type.status.txt';grep -Fx 'strict_exit=0' 'FBFormerHardNumeric2039.status.txt';grep -Fx 'K_exit=0' 'FBFormerHardNumeric2039.status.txt';)
(cd "$FLOW";printf '%s  %s\n' '3775c09162ea62f4bc986dc89be605dfa226e4788d16b7f6be67c1f94cb12a60' 'FORMER-FLOW-ACCEPTED.sha256' | sha256sum -c -;sha256sum -c 'FORMER-FLOW-ACCEPTED.sha256' >/dev/null;grep -Fx 'strict_exit=0' 'FBFormerFlowBridge2039.status.txt';grep -Fx 'K_exit=0' 'FBFormerFlowBridge2039.status.txt';grep -Fx 'strict_exit=0' 'FBFormerFlowBridge2039Type.status.txt';grep -Fx 'K_exit=0' 'FBFormerFlowBridge2039Type.status.txt';grep -Fx 'strict_exit=0' 'FBFormerFlowNumeric2039.status.txt';grep -Fx 'K_exit=0' 'FBFormerFlowNumeric2039.status.txt';)
(cd "$OPREFIX";printf '%s  %s\n' '34339537fea2b7f782ddec3cc9df730d5a0867dd3253af0b5ecfb322a2de7f76' 'FORMER-OLD-PREFIX-ACCEPTED.sha256' | sha256sum -c -;sha256sum -c 'FORMER-OLD-PREFIX-ACCEPTED.sha256' >/dev/null;grep -Fx 'strict_exit=0' 'FBFAFormerOldPrefix2039.status.txt';grep -Fx 'K_exit=0' 'FBFAFormerOldPrefix2039.status.txt';grep -Fx 'strict_exit=0' 'FBFAFormerOldPrefix2039Type.status.txt';grep -Fx 'K_exit=0' 'FBFAFormerOldPrefix2039Type.status.txt';)
(cd "$RANK";printf '%s  RANK-BAND-PROOF-ACCEPTED.sha256\n' "$RANKHASH" | sha256sum -c -;sha256sum -c RANK-BAND-PROOF-ACCEPTED.sha256 >/dev/null;for M in FinitePostDPRankBandProof2039 FinitePostDPRankBandProofTypeAudit2039;do grep -Fx 'strict_exit=0' "$M.status.txt";grep -Fx 'K_exit=0' "$M.status.txt";done)
(cd "$S";sha256sum -c INITIAL-IMPORTFIX-V2-SOURCE.sha256)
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
mkdir "$W";W=$(cd "$W" && pwd);printf '%s\n' "$TAG" > "$W/selected-band.txt";cp "$S/$MAIN.lean" "$S/$TYPE.lean" "$S/INITIAL-IMPORTFIX-V2-PLAN.json" "$S/INITIAL-IMPORTFIX-V2-SOURCE.sha256" "$W/";printf '%s  RANK-BAND-PROOF-ACCEPTED.sha256\n' "$RANKHASH" > "$W/accepted-rank-band.sha256";cp "$PRIOR" "$W/accepted-selected-stages.json";printf '%s  accepted-selected-stages.json\n' "$PRIORHASH" > "$W/accepted-selected-stages.sha256"
printf 'mem_available_kib=%s\nlean_cap_mib=4800\nfree_disk_bytes=%s\n' "$mem" "$free" > "$W/resource-gate.txt"
cd "$B";source env65.sh;export LEAN_PATH="$W:$RANK:$P105:$P106107:$P108:$DIRECTFAST:$COLOR:$FAST:$DIRECT:$OPREFIX:$HARD:$FLOW:$OOR:$OSCOPE:$ONE:$SELECTED_PATHS:$GEN:$PAID:$OLD:$WIDTH:$XC:$EP:$PURE:$BR:$FD:$SY:$DC:$DB:$A:$F:$R/h3-dot-base-recovery/base/old/math-full:$LEAN_PATH" MIMALLOC_PURGE_DELAY=0
cd "$W";ulimit -s 262144;opts=(--load-dynlib="$ROOT65/runtime/n.so" -j1 -M4800 -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000)
for M in "$MAIN" "$TYPE";do
 set +e;python "$C/run_monitored.py" 90 lean "${opts[@]}" -o "$M.olean" "$M.lean" > "$M.strict.log" 2>&1;s=$?;k=not_run
 if [[ $s == 0 ]];then python "$C/run_monitored.py" 90 leanchecker -v "$M" > "$M.independent.kernel" 2>&1;k=$?;fi
 set -e;printf 'strict_exit=%s\nK_exit=%s\n' "$s" "$k" > "$M.status.txt";cat "$M.status.txt";tail -30 "$M.strict.log"
 [[ $s == 0 && $k == 0 ]] || { echo 'stop first actual issue; preserve prior module evidence; do not retry or evaluate any other band';exit 6; };grep -Fx "replaying $M" "$M.independent.kernel"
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
p=Path('INITIAL-IMPORTFIX-V2-ACCEPTED.sha256');assert not p.exists();paths=sorted(f for f in Path('.').iterdir() if f.is_file());assert p not in paths;rows=[(hashlib.sha256(f.read_bytes()).hexdigest(),f.name) for f in paths]
with p.open('x') as out:out.write(''.join(f'{h}  {n}\n' for h,n in rows))
assert all(hashlib.sha256(Path(n).read_bytes()).hexdigest()==h for h,n in rows)
print('EXACT ONE READY RANK BAND ACTUAL TYPE/K PASS for W13x13 PostDPFA; no other band/whole width')
PY
