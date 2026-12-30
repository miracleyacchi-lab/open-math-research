#!/bin/bash
# Source-only prepared runner. No whole-project import; parent orders small lock slot.
set -euo pipefail
R=${H3_RESTORE_WORKSPACE:-$(cd "$(dirname "$0")/.." && pwd)}
D=$R/h3-dot-dp-coverage2039;V=$R/h3-dot-integration-verified;C=$R/h3-dot-integration-candidates;B=$R/h3-dot-base-recovery/base/v
[[ $# -eq 3 && ! -e "$1" ]] || { echo 'usage: fresh workdir accepted arithmetic dir exact arithmetic olean SHA';exit 5; }; W=$1;PURE=$(cd "$2" && pwd);PURE_SHA=$3
(cd "$PURE";sha256sum -c FINITE-RANK-ENUMERATION-ACCEPTED.sha256 >/dev/null;printf '%s  FiniteRankEnumeration2039.olean\n' "$PURE_SHA" | sha256sum -c -;grep -Fx 'strict_exit=0' FiniteRankEnumeration2039.status.txt;grep -Fx 'K_exit=0' FiniteRankEnumeration2039.status.txt)
F=$V/selected-finite-core-2039-v1;A=$V/selected-DP29-stage-A2039-v1;DB=$V/selected-DP29-stage-B2039-v1;DC=$V/selected-DP29-stage-C2039-v1;SY=$V/selected-DP29-symbolic-2039-v1;FD=$V/finite-dispatch-2039-v1
(cd "$F";sha256sum -c SELECTED-ACTUAL-FINITE-CORE.sha256 >/dev/null;sha256sum -c FAGuard2039.SHA256SUMS >/dev/null;sha256sum -c FinitePortNarrow2039.SHA256SUMS >/dev/null;grep -Fx 'K_exit=0' selected-core.accepted-status.txt;grep -Fx 'K_exit=0' FAGuard2039.status.txt;grep -Fx 'K_exit=0' FinitePortNarrow2039.status.txt)
for s in A B C;do case "$s" in A) X=$A;;B) X=$DB;;C) X=$DC;;esac;(cd "$X";sha256sum -c "DP-STAGE-$s-ACCEPTED.sha256" >/dev/null;grep -Fx 'strict_exit=0' stage.status.txt;grep -Fx 'K_exit=0' stage.status.txt;grep -Fx 'import_audit_exit=0' stage.status.txt;grep -Fx 'import_audit_K_exit=0' stage.status.txt);done
(cd "$SY";sha256sum -c DP29-SELECTED-SYMBOLIC-ACCEPTED.sha256 >/dev/null;for m in FBDP29TrimSelectedSymbolic2039 FAFB_DP29SpecializeSelectedSymbolic2039 DP29SymbolicTypeAudit;do grep -Fx 'K_exit=0' "$m.status.txt";done)
(cd "$FD";sha256sum -c FINITE-DISPATCH-ACCEPTED.sha256 >/dev/null;grep -Fx 'strict_exit=0' FiniteDispatch2039.status.txt;grep -Fx 'K_exit=0' FiniteDispatch2039.status.txt)
(cd "$D";sha256sum -c ENUMERATION-BRIDGE-V4-SOURCE.sha256)
mkdir "$W";W=$(cd "$W" && pwd);cp "$D/FinitePostDPEnumeration2039-v4-individual-noncomputable.lean" "$W/FinitePostDPEnumeration2039.lean";cp "$D/FinitePostDPEnumerationTypeAudit.lean" "$W/";printf '%s  %s\n' "$PURE_SHA" "${PURE#$R/}/FiniteRankEnumeration2039.olean" > "$W/accepted-pure-arithmetic.relative.sha256"
exec 9>"$R/h3-dot-lean.lock";flock -w 1800 9
mem=$(awk '/^MemAvailable:/{print $2}' /proc/meminfo);[[ $mem -ge 4718592 ]] || { echo "Insufficient memory $mem; no attempt";exit 5; }
cap=3350;if [[ $mem -ge 5767168 ]];then cap=4000;fi;if [[ $mem -ge 6710887 ]];then cap=4500;fi;if [[ $mem -ge 6815744 ]];then cap=4800;fi
printf 'mem_available_kib=%s\nlean_cap_mib=%s\n' "$mem" "$cap" > "$W/resource-gate.txt"
cd "$B";source env65.sh;export LEAN_PATH="$W:$R/h3-dot-base-recovery/base/old/math-full:$LEAN_PATH" MIMALLOC_PURGE_DELAY=0
cd "$W";ulimit -s 262144
# Reuse exact accepted pure arithmetic module, no recomputation.
# Actual only accepted selected modules; never import ordinary legacy roots.
export LEAN_PATH="$W:$PURE:$FD:$SY:$DC:$DB:$A:$F:$LEAN_PATH"
opts=(--load-dynlib="$ROOT65/runtime/n.so" -j1 -M"$cap" -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000)
for M in FinitePostDPEnumeration2039 FinitePostDPEnumerationTypeAudit;do
 set +e
 python "$C/run_monitored.py" 180 lean "${opts[@]}" -o "$M.olean" "$M.lean" > "$M.strict.log" 2>&1
 s=$?;k=not_run
 if [[ $s -eq 0 ]];then python "$C/run_monitored.py" 180 leanchecker -v "$M" > "$M.independent.kernel" 2>&1;k=$?;fi
 set -e
 printf 'strict_exit=%s\nK_exit=%s\n' "$s" "$k" > "$M.status.txt";cat "$M.status.txt";cat "$M.strict.log"
 [[ $s == 0 && $k == 0 ]] || exit 6
 grep -Fx "replaying $M" "$M.independent.kernel"
done
python3 - <<'PY'
import re
for f,target in [('FinitePostDPEnumeration2039.strict.log',7),('FinitePostDPEnumerationTypeAudit.strict.log',9)]:
 s=open(f).read();rows=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',s);none=s.count('does not depend on any axioms');assert len(rows)+none==target,(f,len(rows),none,target)
 for row in rows:assert {x.strip() for x in row.split(',') if x.strip()}<={'propext','Classical.choice','Quot.sound'},(f,row)
 print('AXIOM AUDIT PASS',f,target)
PY
sha256sum *.lean *.olean *.strict.log *.independent.kernel *.status.txt resource-gate.txt accepted-pure-arithmetic.relative.sha256 > FINITE-POST-DP-ENUMERATION-ACCEPTED.sha256
