#!/bin/bash
# Single explicitly approved generic grouped coordinate target module; no physical or accepted replay.
set -euo pipefail
R=${H3_RESTORE_WORKSPACE:-$(cd "$(dirname "$0")/.." && pwd)}
P=$R/h3-dot-integration-candidates
S=$P/row154-pairs10-11-coordinate-source2039
FB=$R/h3-dot-fb-lead
QRG=$R/h3-dot-fa-window/qr-group-generic-2039-v5
[[ $# -eq 1 && ! -e "$1" && ${H3_ROW154_COORDTARGET_PARENT_APPROVAL:-} == yes ]] || exit 5
W=$1
test "$(sha256sum "$S/SOURCE-MANIFEST.sha256"|cut -d' ' -f1)" = db15524398c2fbc52a1ccfbf7a03d86c75408cfb08eb28daa68fa7d601befc5f
(cd "$S";sha256sum -c SOURCE-MANIFEST.sha256 >/dev/null)
(cd "$R";sha256sum -c "$S/GENERIC-PROVIDER-MANIFEST.sha256" >/dev/null)
(cd "$FB";sha256sum -c FBSameMarkedGroupAlgebraV3_2039.checksums FBSameMarkedGroupAlgebraV3_2039Type.checksums >/dev/null)
(cd "$QRG";sha256sum -c QRGroupedRowEliminationV3_2039.ACCEPTED.sha256 QRGroupedRowEliminationV3_2039.checksums QRGroupedRowEliminationV3_2039Type.checksums >/dev/null)
grep -Fx "replaying FBCoordinateReceiverQuotientV3" "$FB/FBCoordinateReceiverQuotientV3.kernel.log"
exec 9>"$R/h3-dot-lean.lock";flock -n 9 || { echo 'Lock unavailable; no attempt';exit 5; }
mem=$(awk '/^MemAvailable:/{print $2}' /proc/meminfo)
avail=$(df --output=avail -B1 "$R"|tail -1|tr -d ' ')
[[ $mem -ge 5767168 && $avail -ge 1717986919 ]] || { echo "Resource gate mem=$mem disk=$avail";exit 5; }
cap=3350
limit=1
mkdir "$W";W=$(cd "$W" && pwd)
mods=(FBSMGroupedCoordinateTarget2039)
counts=(1)
for n in "${mods[@]}";do cp "$S/$n.lean" "$S/${n}Type.lean" "$W/";done
cp "$S/SOURCE-MANIFEST.sha256" "$W/"
printf 'mem_available_kib=%s
lean_cap_mib=%s
disk_available_bytes=%s
max_modules=%s
prior_modules_replayed=0
physical_rank_test=none
' "$mem" "$cap" "$avail" "$limit" > "$W/resource-gate.txt"
cd "$R/h3-dot-base-recovery/base/v";source env65.sh
export LEAN_PATH="$W:$QRG:$FB:$R/h3-dot-base-recovery/base/old/math-full:$LEAN_PATH" MIMALLOC_PURGE_DELAY=0
cd "$W";ulimit -s 262144
opts=(--load-dynlib="$ROOT65/runtime/n.so" -j1 -M"$cap" -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000)
for ((j=0;j<limit;j++));do
 n=${mods[$j]};cnt=${counts[$j]}
 set +e
 python3 "$P/run_monitored.py" 65 lean "${opts[@]}" -o "$n.olean" "$n.lean" > "$n.strict.log" 2>&1
 strict=$?;kernel=not_run;audit=not_run;kaudit=not_run
 if [[ $strict == 0 ]];then python3 "$P/run_monitored.py" 65 leanchecker -v "$n" > "$n.kernel.log" 2>&1;kernel=$?;fi
 if [[ $kernel == 0 ]];then python3 "$P/run_monitored.py" 65 lean "${opts[@]}" -o "${n}Type.olean" "${n}Type.lean" > "$n.type.log" 2>&1;audit=$?;fi
 if [[ $audit == 0 ]];then python3 "$P/run_monitored.py" 65 leanchecker -v "${n}Type" > "$n.type.kernel.log" 2>&1;kaudit=$?;fi
 set -e
 printf 'strict_exit=%s\nK_exit=%s\nimport_audit_exit=%s\nimport_audit_K_exit=%s\n' "$strict" "$kernel" "$audit" "$kaudit" > "$n.status.txt"
 cat "$n.status.txt";tail -15 "$n.strict.log"
 if [[ $strict != 0 || $kernel != 0 || $audit != 0 || $kaudit != 0 ]];then
    sha256sum "$n".* "${n}Type".* > "$n.FAILED.sha256";exit 6
 fi
 grep -Fx "replaying $n" "$n.kernel.log"
 grep -Fx "replaying ${n}Type" "$n.type.kernel.log"
 N="$n" CNT="$cnt" python3 - <<'PY'
import re,os
for suf in ('strict.log','type.log'):
 s=open(os.environ['N']+'.'+suf).read()
 rows=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',s);none=s.count('does not depend on any axioms')
 assert len(rows)+none==int(os.environ['CNT']),(suf,len(rows)+none)
 for row in rows:
  names={re.sub(r'\.\{[^}]*\}$','',x.strip()) for x in row.split(',') if x.strip()}
  assert not names-{'propext','Classical.choice','Quot.sound'},names
 print(os.environ['N'],suf,'AXIOMS PASS',len(rows)+none)
PY
 sha256sum "$n".* "${n}Type".* > "$n.ACCEPTED.sha256"
done
sha256sum *.ACCEPTED.sha256 resource-gate.txt SOURCE-MANIFEST.sha256 > ROW154-COORDTARGET-ACCEPTED.sha256
