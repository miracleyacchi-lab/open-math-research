#!/bin/bash
# SOURCE ONLY rank-band conditional coverage and heterogeneous interval metadata; no numerical .all instantiated.
# Parent-ordered shared lock slot, each source strict/K, stop first failure preserve prior object.
set -euo pipefail
R=${H3_RESTORE_WORKSPACE:-$(cd "$(dirname "$0")/../.." && pwd)};D=$R/h3-dot-dp-coverage2039;S=$D/rank-band-proof-aggregation-source2039-v1;C=$R/h3-dot-integration-candidates;B=$R/h3-dot-base-recovery/base/v;V=$R/h3-dot-integration-verified
[[ $# -eq 1 && ! -e "$1" ]] || { echo 'usage fresh W';exit 5; };W=$1
PURE=$V/finite-postDP-enumeration-2039-v1;BR=$V/finite-postDP-enumeration-2039-v3;EP=$V/finite-postDP-executable-core-2039-v1;XC=$V/finite-postDP-executable-core-2039-v3;WIDTH=$V/finite-postDP-width-grid-2039-v1;OLD=$V/finite-postDP-old-keep-done1161-2039-v1;ONE=$V/fa-13x21-one-width-predecessors-2039-v1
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
(cd "$ONE";printf '%s  ONE-WIDTH-PREDECESSORS-ACCEPTED.sha256\n' '7cd4ad8260904c49e1c714995eaa95b0ed7b31f0bcc8a58d170e2d5735b5315e' | sha256sum -c -;sha256sum -c ONE-WIDTH-PREDECESSORS-ACCEPTED.sha256 >/dev/null;for M in FinitePostDPOneWidthChunk2039 FAWidth13x21DPData2039 FAWidth13x21Certificate2039 FAWidth13x21PredecessorTypeAudit2039;do grep -Fx 'K_exit=0' "$M.status.txt";done)
(cd "$S";sha256sum -c RANK-BAND-SOURCE.sha256)
exec 9>"$R/h3-dot-lean.lock";flock -n 9 || { echo lock_busy_no_run;exit 5; };mem=$(awk '/^MemAvailable:/{print $2}' /proc/meminfo);[[ $mem -ge 6815744 ]] || { echo insufficient_mem_no_run;exit 5; };free=$(df -PB1 "$R" | awk 'NR==2{print $4}');[[ $free -ge 1614807040 ]] || { echo disk_floor_no_run;exit 5; }
mkdir "$W";W=$(cd "$W" && pwd);cp "$S/"*.lean "$S/RANK-BAND-PLAN.json" "$S/RANK-BAND-SOURCE.sha256" "$W/"
printf 'mem_available_kib=%s\nlean_cap_mib=4800\nfree_disk_bytes=%s\n' "$mem" "$free" > "$W/resource-gate.txt"
cd "$B";source env65.sh;export LEAN_PATH="$W:$ONE:$OLD:$WIDTH:$XC:$EP:$PURE:$BR:$FD:$SY:$DC:$DB:$A:$F:$R/h3-dot-base-recovery/base/old/math-full:$LEAN_PATH" MIMALLOC_PURGE_DELAY=0
cd "$W";ulimit -s 262144;opts=(--load-dynlib="$ROOT65/runtime/n.so" -j1 -M4800 -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000)
for M in FinitePostDPRankBandProof2039 FinitePostDPRankBandProofTypeAudit2039;do
 set +e;python "$C/run_monitored.py" 35 lean "${opts[@]}" -o "$M.olean" "$M.lean" > "$M.strict.log" 2>&1;s=$?;k=not_run
 if [[ $s == 0 ]];then python "$C/run_monitored.py" 35 leanchecker -v "$M" > "$M.independent.kernel" 2>&1;k=$?;fi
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
p=Path('RANK-BAND-PROOF-ACCEPTED.sha256');assert not p.exists();paths=sorted(f for f in Path('.').iterdir() if f.is_file());assert p not in paths;rows=[(hashlib.sha256(f.read_bytes()).hexdigest(),f.name) for f in paths]
with p.open('x') as out:out.write(''.join(f'{h}  {n}\n' for h,n in rows))
assert all(hashlib.sha256(Path(n).read_bytes()).hexdigest()==h for h,n in rows)
print('EXACT HETEROGENEOUS RANK BAND PROOF SOURCE/TYPE/K PASS; no actual band/.all instantiated')
PY
