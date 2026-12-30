#!/bin/bash
# SOURCE ONLY, future exact generic geometry stages A/B/C, no new concrete point arithmetic.
# Actual slot and all prior stage manifest SHA values must come from parent accepted custody.
set -euo pipefail
R=${H3_RESTORE_WORKSPACE:-$(cd "$(dirname "$0")/../.." && pwd)};D=$R/h3-dot-fa-graft2039;S=$D/generic-geometry-stages-source2039-v1;V=$R/h3-dot-integration-verified;C=$R/h3-dot-integration-candidates;B=$R/h3-dot-base-recovery/base/v
[[ $# -eq 2 && $1 =~ ^[ABC]$ && ! -e "$2" ]] || { echo 'usage: A|B|C fresh W';exit 5; };tag=$1;W=$2;T=$S/$tag;module=SelectedActualFA1335GenericGeometry${tag}2039;audit=SelectedFA1335GenericGeometry${tag}TypeAudit2039
F=$V/selected-finite-core-2039-v1;A=$V/selected-DP29-stage-A2039-v1;DB=$V/selected-DP29-stage-B2039-v1;DC=$V/selected-DP29-stage-C2039-v1;SUP=$V/fa1335-rate-support57-2039-v1
P=$V/fa1335-generic-packet-core-2039-v1;GA=$V/fa1335-generic-geometry-A-2039-v1;GB=$V/fa1335-generic-geometry-B-2039-v1
verify_prior(){ local path=$1 man=$2 hash=$3;[[ $hash =~ ^[0-9a-f]{64}$ ]] || { echo 'missing actual prior accepted manifest SHA';exit 5; };(cd "$path";printf '%s  %s\n' "$hash" "$man" | sha256sum -c -;sha256sum -c "$man" >/dev/null;for v in strict_exit K_exit exact_type_exit exact_type_K_exit;do grep -Fx "$v=0" stage.status.txt;done); }
(cd "$F";sha256sum -c SELECTED-ACTUAL-FINITE-CORE.sha256 >/dev/null;grep -Fx 'K_exit=0' selected-core.accepted-status.txt)
for s in A B C;do case "$s" in A) X=$A;;B) X=$DB;;C) X=$DC;;esac;(cd "$X";sha256sum -c "DP-STAGE-$s-ACCEPTED.sha256" >/dev/null;grep -Fx 'strict_exit=0' stage.status.txt;grep -Fx 'K_exit=0' stage.status.txt;grep -Fx 'import_audit_K_exit=0' stage.status.txt);done
verify_prior "$SUP" FA1335-SUPPORT57-ACCEPTED.sha256 1d2b632d9d579a1c5b3fc4e86efb6c03542442161132f11957d2bd68966c3501
verify_prior "$P" FA1335-GENERIC-PACKET-ACCEPTED-v2.sha256 "${H3_GENERIC_PACKET_ACCEPTED_MANIFEST_SHA:-}";grep -Fx 'raw_identity_exit=0' "$P/stage.status.txt"
project_path="$P:$SUP";case "$tag" in
 A) N=67;E=0;Nr=67;Roots=14;;
 B) N=62;E=1;Nr=61;Roots=14;verify_prior "$GA" FA1335-GENERIC-GEOMETRY-ACCEPTED.sha256 "${H3_GENERIC_GEOMETRY_A_ACCEPTED_MANIFEST_SHA:-}";grep -Fx 'raw_identity_exit=0' "$GA/stage.status.txt";project_path="$GA:$project_path";;
 C) N=41;E=0;Nr=41;Roots=8;verify_prior "$GA" FA1335-GENERIC-GEOMETRY-ACCEPTED.sha256 "${H3_GENERIC_GEOMETRY_A_ACCEPTED_MANIFEST_SHA:-}";verify_prior "$GB" FA1335-GENERIC-GEOMETRY-ACCEPTED.sha256 "${H3_GENERIC_GEOMETRY_B_ACCEPTED_MANIFEST_SHA:-}";grep -Fx 'raw_identity_exit=0' "$GA/stage.status.txt";grep -Fx 'raw_identity_exit=0' "$GB/stage.status.txt";project_path="$GB:$GA:$project_path";;
 esac
(cd "$S";sha256sum -c GENERIC-GEOMETRY-SOURCE.sha256 >/dev/null);(cd "$T";sha256sum -c STAGE-SOURCE.sha256);(cd "$R";sha256sum -c "$S/COMMON-INPUTS.sha256";sha256sum -c "$T/providers.relative.sha256")
[[ $(wc -l < "$T/expected-new.txt") -eq $N && $(wc -l < "$T/generated-extras.txt") -eq $E && $(wc -l < "$T/roots.txt") -eq $Roots && $(wc -l < "$T/raw-original-terminal-map.relative.tsv") -eq $Nr ]]
exec 9>"$R/h3-dot-lean.lock";flock -n 9 || { echo lock_busy_no_run;exit 5; };mem=$(awk '/^MemAvailable:/{print $2}' /proc/meminfo);[[ $mem -ge 7864320 ]] || { echo insufficient_mem_no_run;exit 5; };free=$(df -PB1 "$R" | awk 'NR==2{print $4}');[[ $free -ge 1614807040 ]] || { echo disk_floor_no_run;exit 5; }
mkdir "$W";W=$(cd "$W" && pwd)
cp "$D/BuildSelectedFA1335Diagnostic2039.lean" "$D/RawFA1335DPTerminalsIdentity2039-v2.lean" "$T/"*.lean "$T/"*.txt "$T/"*.sha256 "$T/"*.tsv "$T/stage-plan.json" "$W/";cp "$S/COMMON-INPUTS.sha256" "$S/GENERIC-GEOMETRY-SOURCE.sha256" "$W/"
awk -v root="$R" '{print root "/" substr($0,67)}' "$W/providers.relative.sha256" > "$W/providers.absolute.txt";awk -F '\t' -v root="$R" 'BEGIN{OFS="\t"}{print $1,root "/" $2}' "$W/raw-original-terminal-map.relative.tsv" > "$W/raw-original-terminal-map.absolute.tsv"
printf 'mem_available_kib=%s\nlean_cap_mib=6000\nfree_disk_bytes=%s\n' "$mem" "$free" > "$W/resource-gate.txt"
printf '%s\n' "generic_packet=${H3_GENERIC_PACKET_ACCEPTED_MANIFEST_SHA}" "generic_A=${H3_GENERIC_GEOMETRY_A_ACCEPTED_MANIFEST_SHA:-not_imported}" "generic_B=${H3_GENERIC_GEOMETRY_B_ACCEPTED_MANIFEST_SHA:-not_imported}" > "$W/prior-accepted-gates.txt"
cd "$B";source env65.sh;export LEAN_PATH="$W:$project_path:$DC:$DB:$A:$F:$R/h3-dot-base-recovery/base/old/math-full:$LEAN_PATH" MIMALLOC_PURGE_DELAY=0
cd "$W";ulimit -s 262144;opts=(--load-dynlib="$ROOT65/runtime/n.so" -j1 -M6000 -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000)
set +e
python "$C/run_monitored.py" 150 lean "${opts[@]}" --run BuildSelectedFA1335Diagnostic2039.lean "$module" "$W/roots.txt" "$W/providers.absolute.txt" "$W/imports.txt" "$D/FA1335-graft-external-candidates.txt" "$W/expected-new.txt" "$W/generated-extras.txt" > selected.strict.log 2>&1
s=$?;k=not_run;t=not_run;tk=not_run;raw=not_run
if [[ $s == 0 ]];then mem_k=$(awk '/^MemAvailable:/{print $2}' /proc/meminfo);if [[ $mem_k -ge 7864320 ]];then python "$C/run_monitored.py" 90 leanchecker -v "$module" > selected.independent.kernel 2>&1;k=$?;else k=not_run_memory;fi;fi
if [[ $s == 0 && $k == 0 ]];then python "$C/run_monitored.py" 45 lean "${opts[@]}" -o "$audit.olean" "$audit.lean" > selected.type.log 2>&1;t=$?;fi
if [[ $s == 0 && $k == 0 && $t == 0 ]];then python "$C/run_monitored.py" 45 leanchecker -v "$audit" > selected.type.kernel 2>&1;tk=$?;fi
if [[ $s == 0 && $k == 0 && $t == 0 && $tk == 0 ]];then python "$C/run_monitored.py" 25 lean -j1 -M1536 --run RawFA1335DPTerminalsIdentity2039-v2.lean "$W/raw-original-terminal-map.absolute.tsv" "$W/$module.olean" > selected.raw-identity.log 2>&1;raw=$?;fi
set -e
printf 'strict_exit=%s\nK_exit=%s\nexact_type_exit=%s\nexact_type_K_exit=%s\nraw_identity_exit=%s\n' "$s" "$k" "$t" "$tk" "$raw" > stage.status.txt;cat stage.status.txt;tail -20 selected.strict.log
if [[ -f selected.type.log ]];then tail -15 selected.type.log;fi
if [[ -f selected.raw-identity.log ]];then tail -5 selected.raw-identity.log;fi
[[ $s == 0 && $k == 0 && $t == 0 && $tk == 0 && $raw == 0 ]] || { echo 'STAGE STOPPED, preserve exact evidence/no retry';exit 6; }
grep -Fx "replaying $module" selected.independent.kernel;grep -Fx "replaying $audit" selected.type.kernel;grep -Fx $'COMPARE_TOTAL\t'"$Nr"$'\tmismatches=0' selected.raw-identity.log
python - <<'PY'
import re,json
from pathlib import Path
p=json.loads(Path('stage-plan.json').read_text());s=Path('selected.type.log').read_text();rows=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',s);none=s.count('does not depend on any axioms');assert len(rows)+none==p['root_count']
for row in rows:assert {x.strip() for x in row.split(',')}<={'propext','Classical.choice','Quot.sound'}
log=Path('selected.strict.log').read_text();assert f"STAGE EXACT POSTCHECK expected={p['new_count']} generated_extras={p['generated_extra_count']}" in log
print('EXACT GENERIC ORIGINAL STAGE, TYPE/K AND NONREC RAW IDENTITY PASS; generated rec exact/defeq in checked postcheck')
PY
python - <<'PYFINAL'
from pathlib import Path
import hashlib
p=Path('FA1335-GENERIC-GEOMETRY-ACCEPTED.sha256')
assert not p.exists()
paths=sorted(f for f in Path('.').iterdir() if f.is_file())
assert p not in paths
rows=[(hashlib.sha256(f.read_bytes()).hexdigest(),f.name) for f in paths]
with p.open('x') as out:out.write(''.join(f'{h}  {n}\n' for h,n in rows))
assert all(hashlib.sha256(Path(n).read_bytes()).hexdigest()==h for h,n in rows)
print('Explicit accepted manifest verified',len(rows),'files; excludes itself')
PYFINAL
