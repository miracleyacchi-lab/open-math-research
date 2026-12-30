#!/bin/bash
# Source-only runner. Invoke only after parent confirms accepted F adapter and DP selected core strict+K+type.
set -euo pipefail
R=${H3_RESTORE_WORKSPACE:-$(cd "$(dirname "$0")/../.." && pwd)}
D=$R/h3-dot-base-recovery/restore-custody;C=$R/h3-dot-integration-candidates;B=$R/h3-dot-base-recovery/base/v
[[ $# -eq 3 ]] || { echo 'usage: replay_DP29_selected_symbolic.sh NEW_WORKDIR ACCEPTED_DP_DIR EXACT_DP_OLEAN_SHA256';exit 5; }
W=$1;DP=$(cd "$2" && pwd);DP_SHA=$3
[[ ! -e "$W" && "$DP_SHA" =~ ^[0-9a-f]{64}$ ]] || exit 5
(cd "$DP";sha256sum -c SELECTED-ACTUAL-DP29-CORE.sha256 >/dev/null;printf '%s  SelectedActualDP29Core2039.olean\n' "$DP_SHA" | sha256sum -c -;grep -Fx 'strict_exit=0' selected-DP.status.txt;grep -Fx 'K_exit=0' selected-DP.status.txt;grep -Fx 'import_audit_exit=0' selected-DP.status.txt;grep -Fx 'import_audit_K_exit=0' selected-DP.status.txt)
(cd "$R";sha256sum -c "$DP/accepted-F-core.relative.sha256";sha256sum -c "$DP/accepted-prior-cores.relative.sha256")
# Final selected DP core imports StageB, which imports StageA. Both exact independent accepted stage manifests are required.
prior_paths=''
while IFS= read -r q;do
 [[ -n "$q" ]] || continue
 P="$R/$q"
 case "$(basename "$P")" in *stage-A*) L=A;; *stage-B*) L=B;; *) echo "Unexpected prior stage $P";exit 5;; esac
 (cd "$P";sha256sum -c "DP-STAGE-$L-ACCEPTED.sha256" >/dev/null;grep -Fx 'strict_exit=0' stage.status.txt;grep -Fx 'K_exit=0' stage.status.txt;grep -Fx 'import_audit_exit=0' stage.status.txt;grep -Fx 'import_audit_K_exit=0' stage.status.txt)
 prior_paths="$prior_paths:$P"
done < "$DP/prior-stage-dirs.relative.txt"
[[ -n "$prior_paths" ]] || exit 5
F_REL=$(awk '{print $2}' "$DP/accepted-F-core.relative.sha256");F=$(cd "$R/$(dirname "$F_REL")" && pwd)
(cd "$D";sha256sum -c DP29-SELECTED-SYMBOLIC-SOURCE.sha256;sha256sum -c DP29-SELECTED-SYMBOLIC-RUNNER-V3.sha256)
mkdir "$W";W=$(cd "$W" && pwd);cp "$D"/{FBDP29TrimSelectedSymbolic2039.lean,FAFB_DP29SpecializeSelectedSymbolic2039.lean,DP29SymbolicTypeAudit.lean,DP29-selected-symbolic-adapter-status.json} "$W/"
exec 9>"$R/h3-dot-lean.lock";flock -w 1800 9
mem=$(awk '/^MemAvailable:/{print $2}' /proc/meminfo);[[ $mem -ge 4718592 ]] || { echo "Insufficient memory $mem; no attempt";exit 5; }
cap=3350;if [[ $mem -ge 5767168 ]];then cap=4000;fi;if [[ $mem -ge 6710887 ]];then cap=4500;fi;if [[ $mem -ge 6815744 ]];then cap=4800;fi
printf 'mem_available_kib=%s\nlean_cap_mib=%s\n' "$mem" "$cap" > "$W/resource-gate.txt"
cd "$B";source env65.sh;export LEAN_PATH="$W:$DP$prior_paths:$F:$R/h3-dot-base-recovery/base/old/math-full:$LEAN_PATH" MIMALLOC_PURGE_DELAY=0
cd "$W";ulimit -s 262144
opts=(--load-dynlib="$ROOT65/runtime/n.so" -j1 -M"$cap" -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000)
for M in FBDP29TrimSelectedSymbolic2039 FAFB_DP29SpecializeSelectedSymbolic2039; do
 set +e
 python "$C/run_monitored.py" 1800 lean "${opts[@]}" -o "$M.olean" "$M.lean" > "$M.strict.log" 2>&1
 s=$?;k=not_run
 if [[ $s -eq 0 ]];then python "$C/run_monitored.py" 1800 leanchecker -v "$M" > "$M.independent.kernel" 2>&1;k=$?;fi
 set -e
 printf 'strict_exit=%s\nK_exit=%s\n' "$s" "$k" > "$M.status.txt";cat "$M.status.txt";tail -n10 "$M.strict.log"
 [[ $s -eq 0 && $k == 0 ]] || exit 6
 grep -Fx "replaying $M" "$M.independent.kernel"
 MODULE="$M" python3 - <<'PY'
import os,re
m=os.environ['MODULE'];s=open(m+'.strict.log').read();rows=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',s);none=s.count('does not depend on any axioms');target=4 if m=='FBDP29TrimSelectedSymbolic2039' else 3
assert len(rows)+none==target,(m,'unexpected axiom audit count',len(rows),none)
for r in rows:
 ax={n.strip() for n in r.split(',') if n.strip()};assert ax<={'propext','Classical.choice','Quot.sound'},(m,ax)
print('SYMBOLIC CUT AXIOM AUDIT PASS',m,target)
PY
done
# Separate actual imported-type/axiom audit, not new mathematical proof; preserve exact printed signatures.
set +e
python "$C/run_monitored.py" 1800 lean "${opts[@]}" -o DP29SymbolicTypeAudit.olean DP29SymbolicTypeAudit.lean > DP29SymbolicTypeAudit.strict.log 2>&1
ts=$?;tk=not_run
if [[ $ts -eq 0 ]];then python "$C/run_monitored.py" 1800 leanchecker -v DP29SymbolicTypeAudit > DP29SymbolicTypeAudit.independent.kernel 2>&1;tk=$?;fi
set -e
printf 'strict_exit=%s\nK_exit=%s\n' "$ts" "$tk" > DP29SymbolicTypeAudit.status.txt;cat DP29SymbolicTypeAudit.status.txt;cat DP29SymbolicTypeAudit.strict.log
[[ $ts == 0 && $tk == 0 ]] || exit 6
grep -Fx 'replaying DP29SymbolicTypeAudit' DP29SymbolicTypeAudit.independent.kernel
python3 - <<'PY2'
import re
s=open('DP29SymbolicTypeAudit.strict.log').read();rows=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',s);none=s.count('does not depend on any axioms');assert len(rows)+none==7,(len(rows),none)
for r in rows:assert {x.strip() for x in r.split(',') if x.strip()}<={'propext','Classical.choice','Quot.sound'},r
print('SYMBOLIC ACTUAL IMPORT TYPE/AXIOM AUDIT PASS',len(rows)+none)
PY2
sha256sum *.lean *.olean *.status.txt *.strict.log *.independent.kernel resource-gate.txt DP29-selected-symbolic-adapter-status.json > DP29-SELECTED-SYMBOLIC-ACCEPTED.sha256
