#!/bin/bash
# Actual changed staged route; run one stage per invocation after parent gate.
set -euo pipefail
R=${H3_RESTORE_WORKSPACE:-$(cd "$(dirname "$0")/../.." && pwd)}
D=$R/h3-dot-base-recovery/restore-custody;C=$R/h3-dot-integration-candidates;B=$R/h3-dot-base-recovery/base/v
[[ $# -eq 4 || $# -eq 6 ]] || { echo 'usage: stage A|B|C NEW_W ACCEPTED_F_DIR F_SHA [ACCEPTED_PREV_STAGE_DIR PREV_OLEAN_SHA]';exit 5; }
S=$1;W=$2;F=$(cd "$3" && pwd);F_SHA=$4
[[ ! -e "$W" && "$F_SHA" =~ ^[0-9a-f]{64}$ ]] || exit 5
case "$S" in
 A) [[ $# -eq 4 ]] || exit 5;M=SelectedActualDP29StageA2039;Audit=SelectedDP29StageATypeAudit;AuditFile=SelectedDP29StageATypeAudit.lean;AxCount=1;PrevImport=SelectedActualFiniteCore2039;;
 B) [[ $# -eq 6 ]] || exit 5;M=SelectedActualDP29StageB2039;Audit=SelectedDP29StageBTypeAudit;AuditFile=SelectedDP29StageBTypeAudit.lean;AxCount=2;PrevImport=SelectedActualDP29StageA2039;PrevStage=A;;
 C) [[ $# -eq 6 ]] || exit 5;M=SelectedActualDP29Core2039;Audit=SelectedDP29CoreTypeAudit;AuditFile=SelectedDP29CoreTypeAudit-v2.lean;AxCount=2;PrevImport=SelectedActualDP29StageB2039;PrevStage=B;;
 *) exit 5;;
esac
(cd "$F";sha256sum -c SELECTED-ACTUAL-FINITE-CORE.sha256 >/dev/null;printf '%s  SelectedActualFiniteCore2039.olean\n' "$F_SHA" | sha256sum -c -;grep -Fx 'strict_exit=0' selected-core.accepted-status.txt;grep -Fx 'K_exit=0' selected-core.accepted-status.txt;grep -Fx 'import_audit_exit=0' selected-core.accepted-status.txt;grep -Fx 'audit_v2_K_exit=0' selected-core.accepted-status.txt;sha256sum -c FAGuard2039.SHA256SUMS >/dev/null;grep -Fx 'strict_exit=0' FAGuard2039.status.txt;grep -Fx 'K_exit=0' FAGuard2039.status.txt;sha256sum -c FinitePortNarrow2039.SHA256SUMS >/dev/null;grep -Fx 'strict_exit=0' FinitePortNarrow2039.status.txt;grep -Fx 'K_exit=0' FinitePortNarrow2039.status.txt)
(cd "$D";sha256sum -c DP-SELECTED-V18-CUSTODY.sha256 >/dev/null;sha256sum -c DP-STAGE-PLAN-CUSTODY.sha256)
prev_paths=''
if [[ "$S" != A ]];then
 P=$(cd "$5" && pwd);P_SHA=$6;[[ "$P_SHA" =~ ^[0-9a-f]{64}$ ]] || exit 5
 (cd "$P";sha256sum -c "DP-STAGE-$PrevStage-ACCEPTED.sha256" >/dev/null;printf '%s  %s.olean\n' "$P_SHA" "$PrevImport" | sha256sum -c -;grep -Fx 'strict_exit=0' stage.status.txt;grep -Fx 'K_exit=0' stage.status.txt;grep -Fx 'import_audit_exit=0' stage.status.txt;grep -Fx 'import_audit_K_exit=0' stage.status.txt)
 (cd "$R";sha256sum -c "$P/accepted-prior-cores.relative.sha256")
 prev_paths="$P";while IFS= read -r q;do [[ -n "$q" ]] && prev_paths="$prev_paths:$R/$q";done < "$P/prior-stage-dirs.relative.txt" || true
fi
mkdir "$W";W=$(cd "$W" && pwd)
cp "$D/BuildSelectedDP29Stage2039.lean" "$W/";cp "$D/$AuditFile" "$W/$Audit.lean"
for f in expected-new.txt roots.txt generated-extras.txt providers.tsv;do cp "$D/DP-stage-$S-$f" "$W/";done
cp "$D/DP-selected-v18-external-names.txt" "$W/"
printf '%s\n' "$PrevImport" > "$W/import-selected-prior.txt"
printf '%s  %s\n' "$F_SHA" "${F#$R/}/SelectedActualFiniteCore2039.olean" > "$W/accepted-F-core.relative.sha256"
: > "$W/prior-stage-dirs.relative.txt";cp "$W/accepted-F-core.relative.sha256" "$W/accepted-prior-cores.relative.sha256"
if [[ "$S" != A ]];then
 cat "$P/prior-stage-dirs.relative.txt" > "$W/prior-stage-dirs.relative.txt";printf '%s\n' "${P#$R/}" >> "$W/prior-stage-dirs.relative.txt"
 cat "$P/accepted-prior-cores.relative.sha256" > "$W/accepted-prior-cores.relative.sha256";printf '%s  %s\n' "$P_SHA" "${P#$R/}/$PrevImport.olean" >> "$W/accepted-prior-cores.relative.sha256"
fi
R="$R" W="$W" S="$S" python3 - <<'PY'
from pathlib import Path
import os,csv,hashlib
R=Path(os.environ['R']);W=Path(os.environ['W']);S=os.environ['S'];rows=list(csv.DictReader((W/f'DP-stage-{S}-providers.tsv').open(),delimiter='\t'));assert len(rows)=={'A':531,'B':71,'C':85}[S]
with (W/'providers-absolute.txt').open('x') as o,(W/'provider-recheck.log').open('x') as log:
 for a in rows:
  p=R/a['path'];assert p.is_file() and p.stat().st_size==int(a['bytes']);h=hashlib.sha256()
  with p.open('rb') as f:
   for b in iter(lambda:f.read(1048576),b''):h.update(b)
  assert h.hexdigest()==a['sha256'],a['path'];o.write(str(p)+'\n');log.write(a['path']+' SHA OK\n')
PY
exec 9>"$R/h3-dot-lean.lock";flock -w 1800 9
mem=$(awk '/^MemAvailable:/{print $2}' /proc/meminfo);[[ $mem -ge 4718592 ]] || { echo "Insufficient memory $mem; no attempt";exit 5; }
cap=3350;if [[ $mem -ge 5767168 ]];then cap=4000;fi;if [[ $mem -ge 6710887 ]];then cap=4500;fi;if [[ $mem -ge 6815744 ]];then cap=4800;fi
printf 'mem_available_kib=%s\nlean_cap_mib=%s\n' "$mem" "$cap" > "$W/resource-gate.txt"
cd "$B";source env65.sh
export LEAN_PATH="$W${prev_paths:+:$prev_paths}:$F:$R/h3-dot-base-recovery/base/old/math-full:$LEAN_PATH" MIMALLOC_PURGE_DELAY=0
cd "$W";ulimit -s 262144
opts=(--load-dynlib="$ROOT65/runtime/n.so" -j1 -M"$cap" -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000)
set +e
python "$C/run_monitored.py" 1800 lean "${opts[@]}" --run BuildSelectedDP29Stage2039.lean "$M" "DP-stage-$S-roots.txt" providers-absolute.txt import-selected-prior.txt DP-selected-v18-external-names.txt "DP-stage-$S-expected-new.txt" "DP-stage-$S-generated-extras.txt" > stage.strict.log 2>&1
strict=$?;kernel=not_run;audit=not_run;auditK=not_run
if [[ $strict -eq 0 ]];then python "$C/run_monitored.py" 1800 leanchecker -v "$M" > stage.independent.kernel 2>&1;kernel=$?;fi
if [[ $strict -eq 0 && $kernel -eq 0 ]];then python "$C/run_monitored.py" 1800 lean "${opts[@]}" -o "$Audit.olean" "$Audit.lean" > stage.import-audit.log 2>&1;audit=$?;fi
if [[ $strict -eq 0 && $kernel -eq 0 && $audit -eq 0 ]];then python "$C/run_monitored.py" 1800 leanchecker -v "$Audit" > stage.import-audit.kernel 2>&1;auditK=$?;fi
set -e
printf 'strict_exit=%s\nK_exit=%s\nimport_audit_exit=%s\nimport_audit_K_exit=%s\n' "$strict" "$kernel" "$audit" "$auditK" > stage.status.txt
cat stage.status.txt;grep -m1 '^EXTERNAL NAME PREFLIGHT' stage.strict.log || true;grep -m1 '^STAGE EXACT PREFLIGHT' stage.strict.log || true;grep -m1 '^STAGE EXACT POSTCHECK' stage.strict.log || true;tail -n8 stage.strict.log
[[ $strict == 0 && $kernel == 0 && $audit == 0 && $auditK == 0 ]] || exit 6
grep -Fx "replaying $M" stage.independent.kernel;grep -Fx "replaying $Audit" stage.import-audit.kernel
AXCOUNT="$AxCount" python3 - <<'PY'
import os,re
s=open('stage.import-audit.log').read();rows=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',s);none=s.count('does not depend on any axioms');assert len(rows)+none==int(os.environ['AXCOUNT']),(len(rows),none)
for r in rows:assert {x.strip() for x in r.split(',') if x.strip()}<={'propext','Classical.choice','Quot.sound'},r
print('STAGE IMPORT AXIOM AUDIT PASS',len(rows)+none)
PY
sha256sum BuildSelectedDP29Stage2039.lean "$M.olean" "$Audit.lean" "$Audit.olean" stage.strict.log stage.independent.kernel stage.import-audit.log stage.import-audit.kernel stage.status.txt resource-gate.txt provider-recheck.log "DP-stage-$S-expected-new.txt" "DP-stage-$S-roots.txt" "DP-stage-$S-generated-extras.txt" "DP-stage-$S-providers.tsv" DP-selected-v18-external-names.txt import-selected-prior.txt accepted-F-core.relative.sha256 accepted-prior-cores.relative.sha256 prior-stage-dirs.relative.txt > "DP-STAGE-$S-ACCEPTED.sha256"
sha256sum "DP-STAGE-$S-ACCEPTED.sha256" "$M.olean"
if [[ "$S" == C ]];then cp stage.status.txt selected-DP.status.txt;cp "DP-STAGE-$S-ACCEPTED.sha256" SELECTED-ACTUAL-DP29-CORE.sha256;printf '%s  selected-DP.status.txt\n' "$(sha256sum selected-DP.status.txt | cut -d' ' -f1)" >> SELECTED-ACTUAL-DP29-CORE.sha256;fi
