#!/bin/bash
# Only after parent explicit priority and DP lock release.
set -euo pipefail
R=${H3_RESTORE_WORKSPACE:-$(cd "$(dirname "$0")/.." && pwd)}
C=$R/h3-dot-integration-candidates
F=$R/h3-dot-integration-verified/selected-finite-core-2039-v1
B=$R/h3-dot-base-recovery/base/v
[[ $# -eq 1 && ! -e "$1" ]] || { echo 'usage: fresh workdir';exit 5; }
W=$1
(cd "$F";sha256sum -c SELECTED-ACTUAL-FINITE-CORE.sha256 >/dev/null;sha256sum -c FAGuard2039.SHA256SUMS >/dev/null;sha256sum -c FinitePortNarrow2039.SHA256SUMS >/dev/null;grep -Fx 'strict_exit=0' selected-core.accepted-status.txt;grep -Fx 'K_exit=0' selected-core.accepted-status.txt;grep -Fx 'import_audit_exit=0' selected-core.accepted-status.txt;grep -Fx 'strict_exit=0' FAGuard2039.status.txt;grep -Fx 'K_exit=0' FAGuard2039.status.txt;grep -Fx 'strict_exit=0' FinitePortNarrow2039.status.txt;grep -Fx 'K_exit=0' FinitePortNarrow2039.status.txt)
mkdir "$W"; W=$(cd "$W" && pwd)
cp "$C"/{FiniteOldGuard2039,FiniteDispatch2039,RawFiniteDispatchAudit2039}.lean "$W/"
exec 9>"$R/h3-dot-lean.lock"
flock -n 9 || { echo 'Lock unavailable: no attempt';exit 5; }
mem=$(awk '/^MemAvailable:/{print $2}' /proc/meminfo)
[[ $mem -ge 4718592 ]] || { echo "Insufficient memory $mem; no attempt";exit 5; }
cap=3350
[[ $mem -lt 5767168 ]] || cap=4000
printf 'mem_available_kib=%s\nlean_cap_mib=%s\n' "$mem" "$cap" > "$W/resource-gate.txt"
cd "$B";source env65.sh
export LEAN_PATH="$W:$F:$R/h3-dot-base-recovery/base/old/math-full:$LEAN_PATH" MIMALLOC_PURGE_DELAY=0
cd "$W";ulimit -s 262144
opts=(--load-dynlib="$ROOT65/runtime/n.so" -j1 -M"$cap" -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000)
for m in FiniteOldGuard2039 FiniteDispatch2039; do
  set +e
  python3 "$C/run_monitored.py" 55 lean "${opts[@]}" -o "$m.olean" "$m.lean" > "$m.strict.log" 2>&1
  strict=$?;kernel=not_run
  if [[ $strict -eq 0 ]]; then
    python3 "$C/run_monitored.py" 55 leanchecker -v "$m" > "$m.independent.kernel" 2>&1
    kernel=$?
  fi
  set -e
  printf 'strict_exit=%s\nK_exit=%s\n' "$strict" "$kernel" > "$m.status.txt"
  cat "$m.status.txt"; tail -8 "$m.strict.log"
done
if ! grep -Fxq 'strict_exit=0' FiniteOldGuard2039.status.txt || ! grep -Fxq 'K_exit=0' FiniteOldGuard2039.status.txt ||
   ! grep -Fxq 'strict_exit=0' FiniteDispatch2039.status.txt || ! grep -Fxq 'K_exit=0' FiniteDispatch2039.status.txt; then
  echo 'Failed: preserve logs, no identical retry';exit 6
fi
for m in FiniteOldGuard2039 FiniteDispatch2039;do
  grep -Fx "replaying $m" "$m.independent.kernel"
done
# Kernel independence: literal guard AST and exact 10 theorem raw types
python3 "$C/run_monitored.py" 25 lean -j1 -M700 -DwarningAsError=true --run RawFiniteDispatchAudit2039.lean "$F/SelectedActualFiniteCore2039.olean" FiniteDispatch2039.olean FiniteOldGuard2039.olean > RawFiniteDispatchAudit2039.log 2>&1
grep -Fx 'EXACT ALL GUARDS UNCHANGED; RAW TYPE AUDIT PASS (proof checking separate)' RawFiniteDispatchAudit2039.log
# Standard3/#print axioms from actual strict output
python3 - <<'PY'
import re
for m in ['FiniteOldGuard2039','FiniteDispatch2039']:
 s=open(m+'.strict.log').read(); rows=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',s);none=s.count('does not depend on any axioms')
 assert len(rows)+none==5,(m,len(rows),none)
 for row in rows: assert not {x.strip() for x in row.split(',') if x.strip()}-{'propext','Classical.choice','Quot.sound'},(m,row)
 print(m,'AXIOM AUDIT PASS',len(rows)+none)
PY
sha256sum FiniteOldGuard2039.{lean,olean,strict.log,independent.kernel,status.txt} FiniteDispatch2039.{lean,olean,strict.log,independent.kernel,status.txt} RawFiniteDispatchAudit2039.{lean,log} resource-gate.txt > FINITE-DISPATCH-ACCEPTED.sha256
